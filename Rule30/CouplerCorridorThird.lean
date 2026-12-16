import Rule30.CouplerCorridorSweep
import Rule30.CompassQueueLampMark

/-! Every generated symbol of the second transform is read on
the third sweep. No input-dependent time bound enters the code. -/
namespace Rule30.Coupler.Corridor.Bobbin
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Queue.Flare.Focus.Path (elapsed state live)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (load printed)
open CTS (initial next halted)
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option Elab.async false

open ForwardLoom.Bobbin.Fifo (children letters scan read turns count birth Digit)
open ForwardLoom.Bobbin (offset tip)

def third (u : Word) := finish u.length + (printed u).length

variable (u : Word)

theorem throughout : live source (load u) (third u) := by
  intro i r
  by_cases l : i<finish u.length
  · exact available u _ l
  change line source (load u) i≠[]
  have v := offset (load u) (printed u) [] (finish u.length)
    (i-finish u.length) (by rw [List.append_nil];exact otherSweep u)
    (by unfold third at r;omega)
  rw [Nat.add_sub_of_le (by omega)] at v
  exact v.1

theorem limit : third u≤15*u.length+1 := by
  have r := bounded u
  unfold third finish
  omega

theorem restored : tape u (third u)=children (count 1 u).ones := by
  have v := ForwardLoom.Bobbin.Fifo.produced (load u) (finish u.length)
  have r : line source (load u) (finish u.length)=printed u := otherSweep u
  rw [residues u,r] at v
  exact v

theorem size (d : Digit) : (count d u).ones.length≤u.length := by
  induction u generalizing d with
  | nil => exact Nat.le_refl _
  | cons b u ih =>
    cases b
    · exact Nat.le_succ_of_le (ih (d+1))
    exact Nat.succ_le_succ (ih d)

theorem family (v : List Digit) : (children v).length≤5*v.length := by
  induction v with
  | nil => exact Nat.le_refl 0
  | cons b v ih =>
    have z : ∀ i : Digit, (birth i).length≤5 := by decide +kernel
    have w := z b
    rw [children,List.flatMap_cons,List.length_append,←children,List.length_cons]
    omega

theorem enough : moment u (third u)≤depth u.length := by
  apply Nat.mul_le_mul_left
  change launch (3*third u) (tape u (third u))-launch _ _≤_
  rw [restored]
  have z : Queue.limit (3*third u) (children (count 1 u).ones)≤60*u.length+3 := by
    have a := limit u
    have b := size u 1
    have c := family (count 1 u).ones
    unfold Queue.limit
    omega
  exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Queue.range _ _).2
    (Nat.pow_le_pow_right (by decide) z))

def probe (i : Nat) := q.tap (3*i+1)
def stamp (i : Nat) := elapsed source (load u) i+skip (3*i) false
def sample (i : Nat) :=
  run (row u) (q.P*stamp u i) (origin u.length+probe i+↑(q.P*stamp u i:Nat))

theorem sampleBit (i : Nat) (b : i<third u) :
    sample u i=true ↔ (tape u i).head?=some true := by
  have h : live source (load u) i := fun _ l => throughout u _ (by omega)
  have z : q.tap (limitRank u.length)≤probe i := by
    apply Int.le_of_lt
    apply q.decreasing
    have a := limit u
    unfold limitRank
    omega
  rw [sample,retained _ _ _ z,stamp,←Nat.add_assoc,(Focus.Path.reaches h).2]
  exact Lamp.head ..

theorem head (i : Nat) (b : i<(printed u).length) :
    sample u (finish u.length+i)=(printed u)[i]?.getD false := by
  have v := offset (load u) (printed u) [] (finish u.length)
    i (by rw [List.append_nil];exact otherSweep u) b
  rw [←v.2,Bool.eq_iff_iff,sampleBit _ _ (by unfold third;omega)]
  unfold tip tape
  cases (line source (load u) (finish u.length+i)).head? <;> simp

end Rule30.Coupler.Corridor.Bobbin
