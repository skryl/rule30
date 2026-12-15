import Rule30.ForwardLoomSelectInterval

/-! Every full generated tape occurs earlier on both orbits.
The actual U boundary is a live, unmarked command. -/
namespace Rule30.SparseTag.Select
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (elapsed state)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

variable (d : Nat) (xs : Line) (b : Bool)

theorem earlier {j : Nat} (l : j≤base d xs) :
    elapsed program (raw d xs b) j<age d xs := by
  cases b
  · apply Nat.lt_trans _ (interval d xs).1
    exact Focus.Path.earlier (loaded d xs false) rfl
      (fun u g => (path d xs false).live u (by unfold cut at g;unfold index;omega))
      (by unfold cut;omega)
  rw [ageEq]
  exact Focus.Path.earlier (loaded d xs true) rfl (path d xs true).live (by unfold index;omega)

theorem physical (r : Nat) (l : r≤d) :
    let c := clock d xs b
    let j := Lift.command d (inner xs b) r
    let u := elapsed program (raw d xs b) j
    let v := Lift.raise r (line xs b)
    u<age d xs ∧ c.State (atPhase 0 (stream v)) u ∧
      c.parse (c.row u) (3*j) (stream v)=true := by
  have a : Lift.command d (inner xs b) r≤base d xs := by
    change Lift.command d (inner xs b) r≤Lift.joint d (inner xs b)
    have h : Lift.size 0 (inner xs b)≤Lift.size r (inner xs b) := by
      unfold Lift.size
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (by omega : 0≤r)))
    unfold Lift.joint Lift.command
    omega
  have g := moving d xs b (Lift.command d (inner xs b) r)
    (fun j f => (path d xs b).live j (by unfold index;omega))
  dsimp only at g ⊢
  have h : state program (raw d xs b) (Lift.command d (inner xs b) r)=
      Lift.stage (line xs b) r := (Lift.pass d (inner xs b) false r l).1
  rw [h] at g
  exact ⟨earlier d xs b a,g.1,g.2.1⟩

theorem unmarked :
    let w := raw d xs true
    let c := clock d xs true
    let i := index d xs
    let s := state program w i
    c.State s (age d xs) ∧ c.parse (c.row (age d xs)) (3*i) s.tape=true ∧
      s.phase.val=0 ∧ s.tape.head?=some true ∧ ∀j≤i,¬Mark (state program w j) := by
  have h := moving d xs true (index d xs) (before d xs true).live
  dsimp only at h ⊢
  rw [←ageEq] at h
  exact ⟨h.1,h.2.1,by rw [generated];rfl,head d xs true,
    fun j l => (before d xs true j (by omega)).2⟩

theorem timely {i : Nat} (h : Mark (state program (raw d xs b) i)) :
    (station d xs).ticks<Record.stamp (raw d xs b) i := by
  have l : index d xs<i := Nat.lt_of_not_ge fun z => (before d xs b i (by omega)).2 h
  have a : Focus.Path.live program (raw d xs b) i := by
    intro j g f
    rw [state,show i=j+(i-j) by omega,Focus.Path.plus] at h
    exact Rotor.Front.Pair.Compass.Queue.silent (p:=target) f _ h
  change (clock d xs b).P*age d xs<_
  rw [(trace d xs b).time]
  apply Nat.mul_lt_mul_of_pos_left _ (clock d xs b).positive
  cases b
  · apply Nat.lt_trans (interval d xs).2
    exact Focus.Path.earlier (loaded d xs false) rfl a (by unfold cut;unfold index at l;omega)
  rw [ageEq]
  exact Focus.Path.earlier (loaded d xs true) rfl a l

end Rule30.SparseTag.Select
