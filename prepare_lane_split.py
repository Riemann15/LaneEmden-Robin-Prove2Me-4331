"""Generate exact split-format proofs and independently audit the type of each.
No platform uploads or authentication. On GitHub run under lake env --validate.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
STAGE = ROOT / "lane_split"
PIN = "0df444a360eaa60ab8c11dca51a86af692955474"
SOURCE = "https://github.com/Riemann15/LaneEmden-Robin-Prove2Me-4331/blob/116301d/"
MODULES = [
    ("LaneEmdenPhasePlane", "LaneEmdenRobin", "RafikLaneEmden_PhasePlane", 9),
    ("LaneEmdenBarrier", "LaneEmdenRobin", "RafikLaneEmden_Barrier", 21),
    ("LaneEmdenCrossings", "LaneEmdenRobin", None, 2),
]
SCOPE = ("Rafik Zeraoulia, Symmetry breaking for the planar Lane–Emden equation "
         "with Robin boundary conditions, DOI 10.1016/j.nonrwa.2026.104752. "
         "Partial formalization of the phase-plane reduction and conditional "
         "two-zero result; not a complete PDE symmetry-breaking theorem.")
DECL = re.compile(r"^(?:(?:noncomputable )?def |theorem )", re.M)
THEOREM = re.compile(r"^theorem ([^\s]+)")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def digest(b): return hashlib.sha256(b).hexdigest()
def read(p): return p.read_text(encoding="utf-8")
def write(path, s):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(s,encoding="utf-8",newline="\n")
def write_json(path, obj): write(path,json.dumps(obj,ensure_ascii=False,indent=2)+"\n")
def module_path(name): return "Theorems.Thm_" + name.replace(".","_")
def def_path(name): return "Definitions.Def_" + name
def lean_path(name): return STAGE / (name.replace(".","/")+".lean")

def split_body(text):
    assert text.count("\nend LaneEmdenRobin") == 1
    text = text.split("\nend LaneEmdenRobin",1)[0]
    matches = list(DECL.finditer(text))
    for i,m in enumerate(matches):
        end = matches[i+1].start() if i+1<len(matches) else len(text)
        raw = text[m.start():end].rstrip()
        raw = re.split(r"\n(?:/[-]|--)",raw,maxsplit=1)[0].rstrip()
        yield raw,text.count("\n",0,m.start())+1

def prepare():
    hashes=json.loads(read(ROOT/"source_hashes.json"))
    if any(digest((ROOT/n).read_bytes())!=h for n,h in hashes.items()):
        raise SystemExit("Source hash mismatch")
    if not all(m[0]+".lean" in hashes for m in MODULES):
        raise SystemExit("Source inventory incomplete")
    manifest=json.loads(read(ROOT/"lake-manifest.json"))
    if next(p for p in manifest["packages"] if p["name"]=="mathlib")["rev"]!=PIN:
        raise SystemExit("Wrong Mathlib revision")
    if read(ROOT/"lean-toolchain").strip()!="leanprover/lean4:v4.33.1":
        raise SystemExit("Wrong toolchain")
    records=[]; bundles=[]; all_imports=[]; known_defs=[]
    for mod,ns,bundle,expected in MODULES:
        text=read(ROOT/(mod+".lean"))
        declared=list(split_body(text))
        authored=[(d,line) for d,line in declared if THEOREM.match(d)]
        definitions=[d for d,_ in declared if not THEOREM.match(d)]
        if len(authored)!=expected:
            raise SystemExit("Unexpected theorem count: "+mod)
        own_imports=[line for line in text.splitlines() if line.startswith("import Mathlib.")]
        all_imports.extend(x for x in own_imports if x not in all_imports)
        if bundle:
            pre=["import "+def_path(x) for x in known_defs]+own_imports
            pre=list(dict.fromkeys(pre))
            definition="\n".join(pre)+f"\n\nnoncomputable section\n\nnamespace {ns}\n\n"
            definition+="\n\n".join(definitions)+f"\n\nend {ns}\n"
            write(lean_path(def_path(bundle)),definition)
            bundles.append({"definition_name":bundle,"definition_title":mod+" definitions",
                "definition":definition,"env":PIN,"private":True,"source":SOURCE+mod+".lean",
                "tags":["lane-emden-robin-zeraoulia"],"natural_language_statement":SCOPE})
            known_defs.append(bundle)
        elif definitions:
            raise SystemExit("Unexpected definitions in "+mod)
        for decl,line in authored:
            m=THEOREM.match(decl)
            name=ns+"."+m[1]
            raw=decl[m.end():]
            cut=raw.find(" :=")
            if cut<0: raise SystemExit("No proof boundary: "+name)
            head,proof=raw[:cut],raw[cut+3:]
            if not proof.lstrip().startswith("by"):
                raise SystemExit("Unexpected body: "+name)
            deps=[]
            for prior in records:
                short=prior["name"].rsplit(".",1)[1]
                if re.search(r"(?<![\w])"+re.escape(short)+r"(?![\w])",head+proof):
                    deps.append(prior["name"])
            imports=["import "+def_path(x) for x in known_defs]
            imports+=["import "+module_path(x) for x in deps]
            # Preserve original module imports through the definition bundles.
            # Additional explicit imports ensure all source-referenced constants remain in scope.
            imports+=own_imports
            preamble="\n".join(dict.fromkeys(imports))+f"\n\nopen {ns}\n\n"
            statement="theorem "+name+head+" := by sorry"
            named=preamble+"theorem "+name+head+" :="+proof+"\n"
            sol=preamble+"theorem solution"+head+" :="+proof+"\n"
            write(lean_path(module_path(name)),named)
            write(STAGE/"Solutions"/("Sol_"+name.replace(".","_")+".lean"),sol)
            write(STAGE/"Statements"/("Stmt_"+name.replace(".","_")+".lean"),preamble+statement+"\n")
            records.append({"name":name,"original_name":name,"original_module":mod,"source_line":line,
                "preamble":preamble,"formal_statement":statement,"dependencies":deps,
                "audited_milestone":True,"env":PIN,"private":True})
    expected_names=json.loads(read(ROOT/"theorems.json"))
    if [r["name"] for r in records]!=expected_names or len(records)!=32 or len(bundles)!=2:
        raise SystemExit("Unexpected theorem or bundle inventory")
    write_json(STAGE/"plan.json",{"mathlib_rev":PIN,"source_hashes":hashes,"definitions":bundles,"theorems":records})
    print("SPLIT PREPARED: 2 definition bundles, 32 theorem files. No platform requests.",flush=True)
    return bundles,records

def validate(bundles,records):
    env=os.environ.copy()
    paths=[str(STAGE)]
    # lake env sets LEAN_PATH to pinned Mathlib's built artifacts; normalize
    # any relative entries before moving to the split directory.
    paths += [str((ROOT/entry).resolve()) for entry in env.get("LEAN_PATH","").split(os.pathsep) if entry]
    env["LEAN_PATH"]=os.pathsep.join(paths)
    log=ROOT/"lane_split_verification.txt"
    with log.open("w",encoding="utf-8") as f:
        def emit(s):
            print(s,flush=True)
            f.write(s+"\n");f.flush()
        def run(path, output=None, cwd=STAGE, extra_env=None):
            args=["lean", "--root="+str(cwd)]
            if output is not None: args += ["-o",str(output)]
            args += [str(path)]
            p=subprocess.run(args,cwd=cwd,env=extra_env or env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf-8",errors="replace")
            if p.stdout.strip(): emit(p.stdout.rstrip())
            if p.returncode: raise SystemExit("Lean check failed: "+str(path))
            return p.stdout
        def audit(text,name):
            m=re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",text)
            if m:
                axioms={s.strip() for s in m.group(1).split(",") if s.strip()}
                if not axioms<=ALLOWED: raise SystemExit("Unexpected axioms: "+name+" "+str(axioms))
            elif "'"+name+"' does not depend on any axioms" not in text: raise SystemExit("Missing audit: "+name)
        for bundle in bundles:
            p=lean_path(def_path(bundle["definition_name"]))
            emit("DEFINITION: "+bundle["definition_name"])
            run(p,p.with_suffix(".olean"))
        solution_types = {}
        for i,r in enumerate(records,1):
            n=r["name"]; p=lean_path(module_path(n))
            emit(f"THEOREM {i}/32: {n}")
            # Build the named theorem with its real proof (never a sorry stub).
            original=read(p)
            write(p,original+"\n#print axioms "+n+"\n")
            try: out=run(p,p.with_suffix(".olean"));audit(out,n)
            finally: write(p,original)
            # Independently check the exact upload-format proof, with no import
            # of its own target theorem.
            sol=STAGE/"Solutions"/("Sol_"+n.replace(".","_")+".lean")
            tmp=STAGE/"AuditSolution.lean"
            outtype=STAGE/"solution_type.txt"
            tail = ("\n#print axioms solution\nopen Lean Meta\n"
                    "set_option pp.fullNames true\nset_option pp.universes true\n"
                    "set_option pp.explicit true\nset_option pp.notation false\n"
                    "run_meta do\n  let ci ← getConstInfo `solution\n"
                    "  let t ← ppExpr ci.type\n"
                    "  IO.FS.writeFile "+json.dumps(str(outtype))+" t.pretty\n")
            write(tmp,read(sol)+tail)
            out=run(tmp);audit(out,"solution")
            solution_types[n]=read(outtype)
            emit("PASS: "+n)
        # Independently compare fully qualified elaborated types of all named
        # originals and their split copies, in separate Lean environments.
        def typefile(imports,names,output):
            ls=["import "+x for x in imports]+["","open Lean Meta","set_option pp.fullNames true","set_option pp.universes true","set_option pp.explicit true","set_option pp.notation false","run_meta do"]
            ls+=["  let names : List Name := ["+", ".join("`"+n for n in names)+"]",
                 "  let mut fields : Array (String × Json) := #[]",
                 "  for n in names do", "    let ci ← getConstInfo n", "    let t ← ppExpr ci.type",
                 "    fields := fields.push (n.toString, Json.str t.pretty)",
                 "  IO.FS.writeFile "+json.dumps(str(output))+" (Json.mkObj fields.toList).pretty"]
            return "\n".join(ls)+"\n"
        a=STAGE/"original_types.json"; b=STAGE/"split_types.json"
        orig=ROOT/"AuditOriginalLaneTypes.lean"
        write(orig,typefile([m[0] for m in MODULES],[r["original_name"] for r in records],a))
        try: run(orig,cwd=ROOT)
        finally: orig.unlink(missing_ok=True)
        spl=STAGE/"AuditSplitLaneTypes.lean"
        write(spl,typefile([module_path(r["name"]) for r in records],[r["name"] for r in records],b))
        run(spl)
        originals=json.loads(read(a)); splits=json.loads(read(b))
        for r in records:
            if not (originals[r["original_name"]]==splits[r["name"]]==solution_types[r["name"]]):
                emit("TYPE MISMATCH: "+r["name"]);raise SystemExit(1)
        write_json(STAGE/"solution_types.json",solution_types)
        emit("SPLIT VERIFICATION SUCCESS: 2 definition bundles, 32 named proofs, 32 solution proofs, 32 matching types.")
        emit("All 32 proof axioms audited. No sorryAx or nonstandard axioms in proofs. No platform submissions.")

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--validate",action="store_true",help="Compile under lake env; requires pinned Mathlib")
    args=parser.parse_args()
    bundles,records=prepare()
    if args.validate:validate(bundles,records)
