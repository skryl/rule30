import Rule30.CouplerCorridorBobbin

/-! Two full Bobbin generations enter the next Queue on the same
woven orbit. The uniform bound uses only the input length. -/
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

open ForwardLoom.Bobbin.Fifo (children letters scan read turns count)
open ForwardLoom.Bobbin (offset)

def mid (n : Nat) := 5*n+1
def finish (n : Nat) := 10*n+1
def moment (u : Word) (i : Nat) := q.P*elapsed source (load u) i
def tape (u : Word) (i : Nat) := line source (load u) i

variable (u : Word)

theorem firstSweep : tape u (mid u.length)=children (letters u) := by
  have e := ForwardLoom.Bobbin.Fifo.produced (load u) 0
  change line source (load u) (0+(load u).length)=children (scan 0 (load u)).ones at e
  rw [ForwardLoom.Bobbin.Fifo.input,ForwardLoom.Bobbin.Fifo.load.length,Nat.zero_add] at e
  exact e

theorem otherSweep : tape u (finish u.length)=printed u :=
  ForwardLoom.Bobbin.Fifo.printedAt _

theorem residues : read (load u) (finish u.length)=count 1 u := by
  rw [finish,←ForwardLoom.Bobbin.Fifo.time,ForwardLoom.Bobbin.Fifo.exact,
    ForwardLoom.Bobbin.Fifo.transduction]

theorem bounded : (printed u).length≤5*u.length := by
  induction u with
  | nil => exact Nat.le_refl 0
  | cons b u ih =>
    rw [printed,List.flatMap_cons,List.length_append,←printed,List.length_cons]
    cases b <;> simp only [if_true,Bool.false_eq_true,if_false,ForwardLoom.Bobbin.X,
      List.length_cons,List.length_nil] <;> omega

theorem available : live source (load u) (finish u.length) := by
  intro i r
  change line source (load u) i≠[]
  by_cases l : i<mid u.length
  · have v := offset (load u) (load u) [] 0 i (by rw [List.append_nil];rfl)
      (by rw [ForwardLoom.Bobbin.Fifo.load.length];exact l)
    rw [Nat.zero_add] at v
    exact v.1
  have v := offset (load u) (children (letters u)) [] (mid u.length)
    (i-mid u.length) (by rw [List.append_nil];exact firstSweep u)
    (by rw [ForwardLoom.Bobbin.Fifo.lettersLength];unfold finish at r;unfold mid at *;omega)
  rw [Nat.add_sub_of_le (by omega)] at v
  exact v.1

theorem through (i : Nat) (l : i≤finish u.length) :
    live source (load u) i := fun k b => available u k (by omega)

theorem physical (i : Nat) (h : live source (load u) i) (j : Int) :
    run (row u) (moment u i) (origin u.length+j+↑(moment u i))=
      (mount u).clock.deck (3*i) (tape u i) j := by
  have z := Mount.installed (mount u) (elapsed source (load u) i) j
  rw [(Focus.Path.reaches h).2] at z
  exact z.symm

theorem correct (i : Nat) (h : live source (load u) i) :
    (mount u).clock.State (config source (load u) i)
      (fun j => run (row u) (moment u i) (origin u.length+j+↑(moment u i))) :=
  ⟨3*i,(Focus.Path.reaches h).1,funext (physical u i h)⟩

theorem moving (i : Nat) (h : live source (load u) i) :
    let y : Row := fun j => run (row u) (moment u i) (origin u.length+j+↑(moment u i))
    (∃ a, (mount u).clock.Move source.size (Queue.data source).length y a) ↔
      tape u i≠[] :=
  ((mount u).clock.transition (mount u).enabled (correct u i h)).1

theorem time : moment u (finish u.length)≤depth u.length := by
  apply Nat.mul_le_mul_left
  change launch _ (tape u (finish u.length))-launch _ _≤_
  rw [otherSweep]
  have z : limit (3*finish u.length) (printed u)≤limitRank u.length := by
    have b := bounded u
    unfold limit limitRank finish
    omega
  exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Queue.range _ _).2
    (Nat.pow_le_pow_right (by decide) (by unfold limitRank at z;omega)))

end Rule30.Coupler.Corridor.Bobbin
