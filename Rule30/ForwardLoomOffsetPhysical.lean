import Rule30.ForwardLoomOffsetWindow

/-! Every full pass appears on the actual upper clock before
the physical tap. This includes all nonsensitive inputs. -/
namespace Rule30.SparseTag.Offset
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (elapsed state)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

variable (d m n : Nat) (b : Bool)

theorem earlier {j : Nat} (l : j≤Select.base d (fields m n)) :
    elapsed program (raw d m n b) j<Select.age d (central (m+n)) := by
  rcases Nat.lt_or_eq_of_le l with g|rfl
  · apply Nat.lt_trans _ (lower d m n b)
    exact Focus.Path.earlier (loaded d m n b) rfl
      (fun i h => (Select.path d (fields m n) b).live i (by unfold Select.index;omega)) g
  exact lower ..

theorem physical (r : Nat) (l : r≤d) :
    let xs := fields m n
    let c := clock d m n b
    let j := Lift.command d (Select.inner xs b) r
    let u := elapsed program (raw d m n b) j
    let v := Lift.raise r (Select.line xs b)
    u<Select.age d (central (m+n)) ∧ c.State (atPhase 0 (stream v)) u ∧
      c.parse (c.row u) (3*j) (stream v)=true := by
  let xs := fields m n
  have a : Lift.command d (Select.inner xs b) r≤Select.base d xs := by
    change Lift.command d (Select.inner xs b) r≤Lift.joint d (Select.inner xs b)
    have h : Lift.size 0 (Select.inner xs b)≤Lift.size r (Select.inner xs b) := by
      unfold Lift.size
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (by omega : 0≤r)))
    unfold Lift.joint Lift.command
    omega
  have g := moving d m n b (Lift.command d (Select.inner xs b) r)
    (fun j f => (Select.path d xs b).live j (by unfold Select.index;omega))
  dsimp only at g ⊢
  have h : state program (raw d m n b) (Lift.command d (Select.inner xs b) r)=
      Lift.stage (Select.line xs b) r := (Lift.pass d (Select.inner xs b) false r l).1
  rw [h] at g
  exact ⟨earlier d m n b a,g.1,g.2.1⟩

theorem timely {i : Nat} (h : Mark (state program (raw d m n b) i)) :
    (station d m n).ticks<Record.stamp (raw d m n b) i := by
  have f := upper d m n b
  dsimp only at f
  have l : Select.index d (fields m n)+14≤i := Nat.le_of_not_lt fun z => (f.2 _ z) h
  have a : Focus.Path.live program (raw d m n b) i := by
    intro j g e
    rw [state,show i=j+(i-j) by omega,Focus.Path.plus] at h
    exact Rotor.Front.Pair.Compass.Queue.silent (p:=target) e _ h
  change (clock d m n b).P*Select.age d (central (m+n))<_
  rw [(trace d m n b).time]
  apply Nat.mul_lt_mul_of_pos_left _ (clock d m n b).positive
  rcases Nat.lt_or_eq_of_le l with g|rfl
  · exact Nat.lt_trans f.1 (Focus.Path.earlier (loaded d m n b) rfl a g)
  exact f.1

end Rule30.SparseTag.Offset
