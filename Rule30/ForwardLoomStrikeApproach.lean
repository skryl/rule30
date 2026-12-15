import Rule30.ForwardLoomStrikeVeto

/-! Every full pass appears on the actual upper clock before
the physical tap. This includes all nonsensitive inputs. -/
namespace Rule30.SparseTag.Strike
open Offset (raw central chosen)
open ForwardLoom.Scale (detector)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (elapsed state)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

variable (d m n : Nat) (b : Bool)

theorem unspaced :
    elapsed program (raw d m n b) (Select.base d (Offset.fields m n))<age d (m+n) := by
  have a := (Focus.Path.reaches (p:=program) (w:=Select.raw d (Offset.fields m n) b)
    (k:=Select.base d (Offset.fields m n)) (fun j g => (Select.path d (Offset.fields m n) b).live j
     (by unfold Select.index;omega))).2
  rw [state,←At,(Select.ready d (Offset.fields m n) b).1] at a
  have u := Select.lower d (central (m+n))
  have z := (Offset.alignment d m n).1
  unfold Select.index at z
  rw [Offset.representative] at u
  apply Offset.order a (arrival d (m+n))
  · rw [length];omega
  change Select.base d (Offset.fields m n)+(stream (Select.line (Offset.fields m n) b)).length<_
  rw [(Offset.tapeSize ..).2,Offset.frameCount,index,Offset.width,parityEq,Offset.last]
  omega

theorem earlier {j : Nat} (l : j≤Select.base d (Offset.fields m n)) :
    elapsed program (raw d m n b) j<age d (m+n) := by
  rcases Nat.lt_or_eq_of_le l with g|rfl
  · apply Nat.lt_trans _ (unspaced d m n b)
    exact Focus.Path.earlier (loaded d m n b) rfl
      (fun i h => (Select.path d (Offset.fields m n) b).live i (by unfold Select.index;omega)) g
  exact unspaced ..

theorem physical (r : Nat) (l : r≤d) :
    let xs := Offset.fields m n
    let c := clock d m n b
    let j := Lift.command d (Select.inner xs b) r
    let u := elapsed program (raw d m n b) j
    let v := Lift.raise r (Select.line xs b)
    u<age d (m+n) ∧ c.State (atPhase 0 (stream v)) u ∧
      c.parse (c.row u) (3*j) (stream v)=true := by
  let xs := Offset.fields m n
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

open ForwardLoom.Balance (changed neighbor)


def priorRow := run (start d m n b) (ticks (Offset.size d (m+n))-1)
def neighborRow := changed (priorRow d m n b) (site (Offset.size d (m+n)))

theorem preceding : step (priorRow d m n b)=run (start d m n b) (station d m n).ticks := by
  have a : 0<age d (m+n) := Nat.lt_of_le_of_lt (Nat.zero_le _) (unspaced d m n b)
  have e : 0<(station d m n).ticks := Nat.mul_pos (clock d m n b).positive a
  rw [(common d m n).2.2.2.1] at e ⊢
  rw [priorRow,←run,show (ticks (Offset.size d (m+n))-1).succ=ticks (Offset.size d (m+n)) by omega]

theorem neighborEffect :
    detector.eventually (neighborRow d m n b) ↔ Reaches (CTS.initial program (raw d m n (!b))) := by
  have e : ¬detector.fires (priorRow d m n b) := by
    apply (actual d m n b).2.2.2
    rw [(common d m n).2.2.2.1];omega
  have f : 1<site (Offset.size d (m+n)) := by unfold site;omega
  rw [neighborRow,ForwardLoom.Balance.subsequent _ (ForwardLoom.Balance.dark _ f e),
    ←(common d m n).2.2.2.2.1,
    ForwardLoom.Balance.shifted (station d m n) (entry d m n b) _ (preceding d m n b),←edit,
    swapped]

theorem neighborOnly (i : Int) :
    neighborRow d m n b i≠priorRow d m n b i ↔
      i=neighbor (priorRow d m n b) (site (Offset.size d (m+n))) :=
  ForwardLoom.Balance.single ..

theorem nonregular : ¬Rotor.Front.Pair.Compass.Ring.Peak.Color.regular
    (fun w => detector.eventually (code.row w)) := by
  apply Offset.nonregular 0
  intro i j
  rw [detects,Offset.detects]

end Rule30.SparseTag.Strike
