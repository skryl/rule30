import Rule30.MotorProgramCascadeTable

/-! At 385 the first gate feeds two later cells. At 396 the full frame
is restored for all tables and operands, with or without the diagnostic. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop.Program.Cascade

variable (m : Table) (j : Pair) (c : Bool) (u : Nat) (e : Bool)

def checkpoint := flipAt e 155 (run (launch m j c u) 385)
def register := change e 71 (word (load (input m j c u)) 35)

theorem returns : runs (input m j c u) 18 :=
  (rolling (k:=18) (initial m j c u) (certificate false).returns).1

theorem resets (i : Nat) (hi : i≤18) :
    run (launch m j c u) (22*i)=start (19+2*↑i) (state (input m j c u) i) :=
  (orbit (j:=19) (k:=i) (by decide) (fun t ht => returns m j c u t (by omega))).1

theorem live35 : live (load (input m j c u)) 35 :=
  fun i hi => (schedule (returns m j c u)).2 i (by omega)

theorem ready : Ready (checkpoint m j c u e) 54 (register m j c u e) := by
  have h : Ready (run (launch m j c u) 385) 54 (word (load (input m j c u)) 35) :=
    ((prepared 19 _).passes (by decide) (live35 m j c u)).1
  rw [checkpoint,h.whole,show (155:Int)=54+30+↑(71:Nat) by decide,flipped]
  exact prepared _ _

theorem stored : Fits (slot m j c) 379 (interim e) (register m j c u e) := by
  have h := Fits.travel (k:=35) (n:=379) (initial m j c u)
  cases e
  · simp only [register,interim,change,↓reduceIte,Bool.false_eq_true]
    exact h
  · simp only [register,interim,↓reduceIte]
    exact h.edit 71

theorem live13 : live (register m j c u e) 13 :=
  (stored m j c u e).pending (k:=13) (certificate e).passes

theorem next : Ready (run (checkpoint m j c u e) 11) 55 (advance (register m j c u e)) := by
  have off : trigger (register m j c u e)=false := by
    cases q : trigger (register m j c u e) with
    | false => rfl
    | true => exact False.elim (live13 m j c u e 0 (by decide) q)
  exact (ready m j c u e).next off

theorem restored : Fits (slot m j c) 367 (saved e) (advance (register m j c u e)) :=
  (stored m j c u e).advance

theorem full :
    run (checkpoint m j c u e) 11=start 55 (advance (register m j c u e)/2^62) := by
  have h := (restored m j c u e).uniform (by decide) (certificate e).frame
  have bound : frame 224<2^62 := by decide
  rw [Nat.shiftRight_zero,Nat.mod_eq_of_lt bound] at h
  rw [(next m j c u e).whole,start]
  apply congrArg (seed 55)
  unfold load
  omega

theorem failure : ¬∃ y, run (checkpoint m j c u e) 33=start 57 y := by
  let w := advance (register m j c u e)
  have read := ((restored m j c u e).trim (k:=355+12) (by decide)).advance
  have b := read.block (by decide) (certificate e).failure
  rw [gates,across_bit,Nat.shiftRight_eq_div_pow] at b
  have frameOk : w=load (w/2^62) := by
    have h := (restored m j c u e).uniform (by decide) (certificate e).frame
    rw [Nat.shiftRight_zero,Nat.mod_eq_of_lt (by decide : frame 224<2^62)] at h
    unfold w load
    omega
  rw [show (33:Nat)=11+22 by decide,run_add,full,show (57:Int)=55+2 by decide,
    cycle_iff,enabled,middle,←frameOk]
  change ¬reuse (advance w/2^54%2^8)=true
  rw [b]
  split <;> decide

theorem single {n z w i r : Nat} {a : Mask} (h : Fits a n z w) (le : i+1≤n)
    (eq : portion z i 1=paint r 1 0 1) :
    w.testBit i=r.testBit a.val := by
  have b := mod_bits (h.block le eq) (show 0<1 by decide)
  rw [Nat.testBit_shiftRight,Nat.add_zero] at b
  rw [b]
  cases r.testBit a.val <;> decide

/-- Both computations on the same row. The first is retained and the
third input remains directly recoverable from a separate cell. -/
theorem record :
    let x := checkpoint m j c u e
    let y := run x 11
    x 155=value m j e ∧ y 148=value m j e ∧ y 164=result m j c e ∧ y 173=(!c) := by
  have h := certificate e
  have r := restored m j c u e
  have a := single (stored m j c u e) (by decide) h.early
  have b := single r (by decide) h.retained
  have d := single r (by decide) h.combined
  have t := mod_bits (r.block (by decide) h.third) (show 0<1 by decide)
  rw [gates,across_bit] at a b
  rw [products,across_bit] at d
  rw [memory,across_bit,Nat.testBit_shiftRight,Nat.add_zero] at t
  have start := ready m j c u e
  have finish := next m j c u e
  refine ⟨(start.data 71).trans a,(finish.data 63).trans b,(finish.data 79).trans d,
    (finish.data 88).trans (t.trans ?_)⟩
  cases c <;> decide

end Rule30.Quick.Seven.Library.Steer.Motor.Loop.Program.Cascade
