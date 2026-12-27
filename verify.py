"""Run after lake build. The --direct flag uses the current Lean search path."""
from pathlib import Path
import hashlib, re, subprocess, sys
if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")
src = Path("submission")
import runpy
emit = runpy.run_path(str(src / "generate_grids.py"))["emit"]
for b in range(2,20):
    assert (src / f"Grid{b:02}.lean").read_text(encoding="utf8") == emit(b)
files = sorted(src.glob("*.lean"))
names = [n for f in files for n in re.findall(r"^theorem (\S+)", f.read_text(encoding="utf8"),re.M)]
assert len(names) == len(set(names)) == 561
assert Path("Audit.lean").read_text().splitlines() == ["import PositiveInclusion"] + ["#print axioms Kite."+n for n in names]
record = Path("local_checks.txt").read_text()
for f in files + list(src.glob("*.py")) + [src/"Proof.md"]:
    data = f.read_bytes()
    if f.suffix == ".lean":
        assert not re.search(rb"\b(sorry|admit|unsafe|axiom|native_decide)\b",data)
    assert hashlib.sha256(data).hexdigest()+"  "+f.name in record
cmd = ["lean"] if "--direct" in sys.argv else ["lake","env","lean"]
out = subprocess.check_output(cmd+["Audit.lean"],text=True)
print(out)
reports = re.findall(r"^'Kite\.([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",out,re.M)
assert [n for n,_ in reports] == names
assert all(not a or set(a.split(", ")) <= {"propext","Quot.sound","Classical.choice"} for _,a in reports)
for name,count in [("wall",40),("compare",2),("small",0),("reflections",0)]:
    log = subprocess.check_output([sys.executable,src/(name+".py")],text=True)
    print(log,flush=True)
    assert log.strip() in record
    assert log.count("unsat")==count
print("561 theorem dependencies audited. All 42 queries, small cases and direct reflection regression passed.")
