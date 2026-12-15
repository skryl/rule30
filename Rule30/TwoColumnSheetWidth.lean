import Rule30.TwoColumnSheetSpace

/-! Physical patch width depends exponentially on the number of
free labels. The operand contribution is quadratic. -/
namespace Rule30.Two.Column.Path.Sheet
open Reach
open Ray (Table Label State)
variable {m : Nat} {p : Table m} {s : State m} {h b i j d n t : Nat}
open Paths (Path Atom Place beginAt)
variable {q : Label m} {free : Mask m} {w : Path m}

theorem count (p : Table m) (free : Mask m) (s : State m) (b h : Nat) :
    (stack (deck p free s b) (h+1)).length=h+1+(allJobs p free s.pc b h).length := by
  induction h with
  | zero =>
    simp [stack,deck,jobs,allJobs,batch,First.through,Nat.add_comm]
  | succ h ih =>
    rw [length,ih]
    simp only [deck,List.length_map,allJobs,jobs,First.through,List.filter_append,
      List.length_append,batch]
    omega

theorem width (p : Table m) (free : Mask m) (s : State m) (b d : Nat) :
    (Stream.encode.data (data (deck p free s b) d)).length≤52*(d+choices free*(b*b))+1 := by
  rw [patch]
  cases d with
  | zero => simp [stack]
  | succ h =>
    rw [count]
    have := total p free s.pc b h
    omega

theorem gate (p : Table 5) (g : Six.Gate.Fixed p) (x y b : Nat) :
    (Stream.encode.data (Six.Gate.generate (Six.Gate.layout b) p x y)).length≤
      52*(Six.Gate.limit b+85*(b*b))+1 := by
  have v : choices Six.Gate.free=85 := by decide
  have f := width p Six.Gate.free ⟨0,x,y⟩ b (Six.Gate.limit b)
  rw [v] at f
  rw [Six.Gate.generate,show (Six.Gate.layout b).length=Six.Gate.limit b from size _ _ _ _ _,
    stack_eq (fun _ l => Six.Gate.equal g x y l)]
  exact f

end Rule30.Two.Column.Path.Sheet
