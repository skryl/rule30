import Rule30.MovingReelPanel

/-! Raw, independently replaceable neighboring inputs to the second
gate. The ordinary circuit is one orbit from a finite input. -/
namespace Rule30.MovingReel

def circuit (a b c d e : Bool) : Row := fun i =>
  if -150657≤i then layout a b c (control b c d e) i else false

variable (a b c d e : Bool)

theorem boundedCircuit (j : Int) (h : j< -150657 ∨ 57≤j) :
    circuit a b c d e j=false := by
  unfold circuit
  split
  · rw [layout,if_neg (by omega),if_neg (by omega)]
  rfl

private theorem sameCone {x y : Row} {d : Int} (h : ∀ i, d≤i → x i=y i)
    (t : Nat) (i : Int) (l : d+↑t≤i) : run x t i=run y t i := by
  induction t generalizing i with
  | zero => exact h _ (by omega)
  | succ t ih =>
    rw [run,run,step,step,ih (i-1) (by omega),ih i (by omega),ih (i+1) (by omega)]

theorem inletValue : run (circuit a b c d e) 11 (-1)=rule a b c := by
  have h : ∀ j, -150657≤j → circuit a b c d e j=layout a b c (control b c d e) j :=
    fun _ l => if_pos l
  exact (sameCone h 11 (-1) (by decide)).trans (linked a b c (control b c d e)).first

theorem channel (z : Bool) :
    Triple (run (launch (circuit a b c d e) z) 103070) (-47572)
      (rule a b c ^^ z) (rule b c d) (rule c d e) := by
  have h : ∀ j, -150657≤j → circuit a b c d e j=layout a b c (control b c d e) j :=
    fun _ l => if_pos l
  have q : ∀ j, -150646≤j → launch (circuit a b c d e) z j=
      launch (layout a b c (control b c d e)) z j := by
    intro j l
    rw [launch,launch,edit,edit,sameCone h 11 j (by omega)]
  have r := (linked a b c (control b c d e)).placed z
  intro i l
  rw [sameCone q 103070 _ (by omega)]
  exact r i l

theorem actual :
    Triple (run (circuit a b c d e) 103081) (-47572)
      (rule a b c) (rule b c d) (rule c d e) := by
  have h := channel a b c d e false
  have v : launch (circuit a b c d e) false=run (circuit a b c d e) 11 := by
    funext i
    simp [launch,edit]
  rw [v,←run_add,Bool.xor_false] at h
  exact h

theorem contact :
    let x := circuit a b c d e
    let y := run x 103081
    (y (-47572)=rule c d e ∧ y (-47571)=(!rule b c d) ∧ y (-47570)=(!run x 11 (-1))) ∧
    run x 103085 (-47572)=rule (rule a b c) (rule b c d) (rule c d e) ∧
    ∀ u v w, run (assign y (-47572) u v w) 4 (-47572)=rule u v w := by
  have h := actual a b c d e
  dsimp only
  refine ⟨?_,?_,fun u v w => (h.assigned u v w).emit⟩
  · rw [inletValue]
    exact h.cells
  rw [show 103085=103081+4 by decide,run_add]
  exact h.emit

end Rule30.MovingReel
