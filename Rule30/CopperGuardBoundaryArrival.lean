import Rule30.CopperGuardBoundarySweep

/-!
The designated high belongs to an actual writing phase of
generation two exactly on halting inputs. There are unboundedly
many *earlier* writing invocations within this same generation.
-/
namespace Rule30.Copper.GuardBoundary
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (data records)
open GuardPier (Ready Flight)

open Track.Fixed (source)
open Track.Shape (table)

theorem split {w : Word} {j : Nat} (e : w[j]?=some false) :
    ∃u v, w=u++false::v ∧ u.length=j := by
  have l := (List.getElem?_eq_some_iff.mp e).choose
  have h : (w.drop j).head?=some false := by rw [List.head?_drop,e]
  cases g : w.drop j with
  | nil => rw [g] at h;exact nomatch h
  | cons b v =>
    rw [g,List.head?_cons,Option.some.injEq] at h
    subst b
    exact ⟨w.take j,v,by rw [←g,List.take_append_drop],
      List.length_take_of_le (Nat.le_of_lt l)⟩

theorem writing (P w : Word) (k : Nat) (h : w[k]?=some false) (a : k%2=0) :
    Ready (table P) (Weave.input w) (8*w.length+(12*k+2)) ∧
      Track.Fires (CTS.initial (table P) (Weave.input w)) 2 (8*w.length+(12*k+2)) := by
  constructor
  · obtain ⟨u,v,rfl,rfl⟩ := split h
    exact generated P u v
  have q := Track.Shape.second_fires P h
  rw [a] at q
  exact q

variable (x y : Nat)

def command := (tape x y).length+(12*slot y+2)
def Invocation :=
  command x y<20*(data x y).length ∧
    Track.Fires (CTS.initial source (tape x y)) 2 (command x y)

theorem hit (h : y<x) :
    Ready source (tape x y) (command x y) ∧ Invocation x y := by
  have l := (actual x y).mpr h
  have g := writing Track.Fixed.P (data x y) (slot y) (present h) (even y)
  unfold Invocation command
  rw [records,show tape x y=Weave.input (data x y) from rfl]
  exact ⟨g.1,by omega,g.2⟩

theorem criterion : Invocation x y ↔ y<x := by
  constructor
  · intro h
    apply (actual x y).mp
    have g := h.1
    rw [command,records] at g
    omega
  exact fun h => (hit _ _ h).2

theorem earlier (h : y<x) (n : Nat) (l : 2*n<slot y) :
    ∃j, (tape x y).length+24*n+2≤j ∧ j≤(tape x y).length+24*n+3 ∧
      j<command x y ∧ ∃a, (a=2 ∨ a=3) ∧
        Track.Fires (CTS.initial source (tape x y)) a j := by
  have u := Nat.lt_trans l ((actual x y).mpr h)
  have g := Track.Shape.second_fires Track.Fixed.P
    (List.getElem?_eq_getElem u)
  rw [show 2*n%2=0 by omega] at g
  rw [command,records,show tape x y=Weave.input (data x y) from rfl]
  refine ⟨_,?_,?_,?_,_,?_,g⟩ <;> cases (data x y)[2*n] <;> simp [Bool.toNat] <;> omega

end Rule30.Copper.GuardBoundary
