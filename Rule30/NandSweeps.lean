import Rule30.NandReplay

/-!
Three sweeps of an expanding set of original addresses.
The first sweep leaves the selected update, the second
uses the first result and a fresh command, and the third
uses the second result and a copy of the first right output.
All subsequent sweeps use the same initial condition.
-/
namespace Rule30.NandPair
open Pulse BlockReturn Packet

namespace Sweep

def one (x y : Bool) := y ^^ !x
def two (x y z : Bool) := one x y ^^ !z

theorem eq_two (x y z : Bool) : two x y z = (y ^^ x ^^ z) := by decide +revert

/-- The exact part of one stage needed for the three sweeps. -/
structure Trace (r : Row) (i base : Nat) (x y z : Bool) : Prop where
  pair : Pair (cell r (base+155)) i x y z
  window : Has (cell r (base+174)) (left i) 11 (Replay.context x y z)
  later : cell r (base+179) (left i) = two x y z
  copy : cell r (base+179) (left i+1) = (z ^^ x)
  masked : cell r (base+179) (left i+2) = (x && !z)
  restored : cell r (base+180) (left i) = y

variable {r : Row} {x y z : Bool} {i base : Nat}

theorem Trace.writes (h : Trace r i base x y z) :
    cell r (base+160) (left i) = one x y ∧
    cell r (base+160) (right i) = (z ^^ x) := by
  have l := h.pair.new1.op
  have u := h.pair.new2.op
  rw [← Writeback.step_rows] at l u
  exact ⟨l,u⟩

theorem Trace.controls (h : Trace r i base x y z) :
    cell r (base+174) (left i) = !one x y ∧
    cell r (base+174) (left i+3) = !z := by
  have e := Replay.raw x y z
  rw [h.window _ (by decide),h.window _ (by decide),Int.natCast_zero,Int.add_zero,
    show (y ^^ x) = !one x y by cases y <;> cases x <;> decide] at e
  exact e

theorem initial (p : Program) (s : Bool) (i : Nat) :
    Trace (seed p s) i (clock i) (eval p s i) (p i).1 (p i).2 := by
  have h := actual_ready p s i
  have v := Replay.window h
  obtain ⟨u,f,g⟩ := Replay.output h
  have w := Replay.restore h
  simp only [← run_add,Nat.zero_add] at v u f g w
  obtain ⟨a,b,c,d⟩ := geometry i
  obtain ⟨_,_,_,_,l,k,t,o,_⟩ := autonomous h
  simp only [← run_add,Nat.zero_add] at l k t o
  constructor
  · constructor
    · rw [cell,a];exact l
    · rw [cell,b];exact k
    · rw [← Writeback.step_rows]
      constructor <;> rw [cell]
      · rw [show left i-1+↑(clock i+155+5:Nat)=index i-91-1 by omega];exact t.high
      · rw [show left i+↑(clock i+155+5:Nat)=index i-91 by omega];exact t.op
      rw [show left i+1+↑(clock i+155+5:Nat)=index i-91+1 by omega];exact t.data
    rw [← Writeback.step_rows]
    constructor <;> rw [cell]
    · rw [show right i-1+↑(clock i+155+5:Nat)=index i-64-1 by omega];exact o.high
    · rw [show right i+↑(clock i+155+5:Nat)=index i-64 by omega];exact o.op
    rw [show right i+1+↑(clock i+155+5:Nat)=index i-64+1 by omega];exact o.data
  · intro j hj
    rw [cell,show left i+↑j+↑(clock i+174:Nat)=index i-77+↑j by omega]
    exact v _ hj
  · rw [cell,show left i+↑(clock i+179:Nat)=index i-72 by omega,eq_two]
    exact u
  · rw [cell,show left i+1+↑(clock i+179:Nat)=index i-71 by omega]
    exact f
  · rw [cell,show left i+2+↑(clock i+179:Nat)=index i-70 by omega]
    exact g
  rw [cell,show left i+↑(clock i+180:Nat)=index i-71 by omega]
  exact w

theorem blank (p : Program) (s : Bool) : Blank (seed p s) (3:Nat) := by
  intro i hi
  simp [seed,Packet.Machine.initial,if_neg (by omega : ¬i<0),Nat.testBit_and,
    Plan.Packed.ones_bit,show reader.size=4 by rfl,show ¬i.toNat<4 by omega]

/-- Cycle n sweeps stages 0 through n. -/
def span (n : Nat) := 312*(n+1)*period n
def epoch (n phase : Nat) := (3*n+phase)*span n
def whenAt (n phase i : Nat) := epoch n phase + clock i

theorem length (n : Nat) : 312*(n+1) ≤ span n :=
  Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

theorem monotone (n : Nat) : span n ≤ span (n+1) := by
  apply Nat.mul_le_mul (by omega)
  exact Nat.pow_le_pow_right (by decide) (by omega : 3+(252+466*n) ≤ 3+(252+466*(n+1)))

theorem separated {i n : Nat} (hi : i ≤ n) (phase j : Nat) :
    whenAt n phase i+180 < whenAt n (phase+1) j := by
  have bound := length n
  unfold whenAt epoch clock
  rw [← Nat.add_assoc (3*n) phase, Nat.succ_mul (3*n+phase) (span n)]
  omega

theorem expanded {i n : Nat} (hi : i ≤ n) (j : Nat) :
    whenAt n 2 i+180 < whenAt (n+1) 0 j := by
  have g := separated hi 2 j
  apply Nat.lt_of_lt_of_le g
  unfold whenAt epoch
  rw [show 3*(n+1)+0=3*n+(2+1) by omega]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (monotone n)) _

variable {n : Nat}

theorem suffix (p : Program) (s : Bool) (hi : i ≤ n) (phase t : Nat) :
    Above (left i-1) (cell (seed p s) (whenAt n phase i+t))
      (cell (seed p s) (clock i+t)) := by
  intro j hj
  have bound : -(↑(252+466*n:Nat):Int) ≤ j := by unfold left at hj;omega
  have rep (k : Nat) :
      cell (seed p s) (clock i+t+k*period n) j = cell (seed p s) (clock i+t) j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,period,periodic (blank p s) _ _ _ bound]
      exact ih
  rw [show whenAt n phase i+t = clock i+t+((3*n+phase)*(312*(n+1)))*period n by
    unfold whenAt epoch span
    rw [Nat.mul_assoc (3*n+phase)]
    omega]
  exact rep _

theorem visit (p : Program) (s : Bool) (hi : i ≤ n) (phase : Nat) :
    Trace (seed p s) i (whenAt n phase i) (eval p s i) (p i).1 (p i).2 := by
  have u := initial p s i
  have e := suffix p s hi phase
  constructor
  · exact u.pair.agree (e _)
  · intro j hj
    exact (u.window j hj).trans (e _ _ (by omega)).symm
  · exact (e _ _ (by omega)).trans u.later
  · exact (e _ _ (by omega)).trans u.copy
  · exact (e _ _ (by omega)).trans u.masked
  exact (e _ _ (by omega)).trans u.restored

/-- All three passes have different time windows. The first
and second results are both consumed at later visits to the
same raw address. The next cycle has one more active address. -/
theorem cycle (p : Program) (s : Bool) (hi : i ≤ n) :
    let r := seed p s
    let a := left i
    let t := whenAt n 0 i
    let u := whenAt n 1 i
    let v := whenAt n 2 i
    let w := whenAt (n+1) 0 i
    let x := eval p s i
    let y := (p i).1
    let z := (p i).2
    cell r (t+155) a = y ∧
    cell r (t+160) a = one x y ∧
    cell r (u+160) a = cell r (t+160) a ∧
    cell r (u+174) (a+3) = !z ∧
    cell r (u+179) a = (cell r (t+160) a ^^ cell r (u+174) (a+3)) ∧
    cell r (v+179) a = cell r (u+179) a ∧
    cell r (v+179) (a+1) = cell r (t+160) (right i) ∧
    cell r (v+180) a = (cell r (u+179) a ^^ cell r (v+179) (a+1)) ∧
    cell r (w+155) a = cell r (v+180) a := by
  have a := visit p s hi 0
  have b := visit p s hi 1
  have c := visit p s hi 2
  have d := visit p s (Nat.le.step hi) 0
  dsimp only
  rw [a.pair.old1,a.writes.1,a.writes.2,b.writes.1,b.controls.2,b.later,c.later,c.copy,
    c.restored,d.pair.old1]
  have eq : ∀ x y z, y = (two x y z ^^ (z ^^ x)) := by decide
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,eq _ _ _,rfl⟩

end Sweep
end Rule30.NandPair
