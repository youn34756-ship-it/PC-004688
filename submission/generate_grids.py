"""Produce explicit small-parent certificates. Lean verifies list coverage."""
from pathlib import Path

def emit(b):
    parent = "BatchGrid" if b > 16 else f"Grid{b+3:02}"
    lines = ["import "+parent, "", "namespace Kite", "",
             "set_option maxHeartbeats 50000000", ""]
    for a in range(1, b):
        cs = []
        D = 0
        for q in range(b+1, 8*b):
            for s in (-1, 1):
                p, r = divmod(a*q+s, b)
                if r == 0 and 0 < p < q and (p+q)%2 and (a+b)%2:
                    cs.append(f"({p},{q})")
                    D = s*(q-b) % (2*b)
        lines += [f"theorem grid_{b}_{a} : checks {a} {b} {D} [{','.join(cs)}] := by",
                  "  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel", ""]
    lines += [f"theorem cases_{b} (a : Int) (lo : 0<a) (hi : a<{b}) :",
              f"    ∃ D cs, checks a {b} D cs := by",
              "  have e : " + " ∨ ".join(f"a={a}" for a in range(1,b)) + " := by omega",
              "  rcases e with " + "|".join(["rfl"]*(b-1))]
    for a in range(1,b):
        lines += [f"  · exact ⟨_,_,grid_{b}_{a}⟩"]
    return "\n".join(lines+["", "end Kite", ""])

if __name__ == "__main__":
    for b in range(2,20):
        Path(__file__).with_name(f"Grid{b:02}.lean").write_text(emit(b),encoding="utf-8")
