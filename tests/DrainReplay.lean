import Rule30.DrainCompiled

/-! Standalone byte-level cross-check. This executable is not a proof input. -/
open Rule30

def sample : Plan.Target where
  prog := ⟨2,by decide,fun i => if i.val=0 then [true] else []⟩
  mark := ⟨1,by decide⟩
  width := 2
  expands := by decide
  fits := by
    intro i
    change (if i.val=0 then [true] else []).length≤2
    split <;> decide

def binary (v : List Bool) : String :=
  String.mk (v.map fun b => if b then '1' else '0')

def main : IO Unit := do
  let p := Drain.compile sample
  for a in List.ofFn p.rules do
    IO.println (binary a)
  IO.println (binary (Drain.seed sample [true,false]))
