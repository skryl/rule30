import Rule30.CopperCodaPrefix
import Rule30.CopperGuardBeaconMove

/-! Every literal retimed head is on the same orbit, including all commands beyond the supplied prefix. The local listener receives independent copies for the prefix only. -/
namespace Rule30.Copper.Coda
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Carillon (Stream Token)
open Ruler (frame)


set_option Elab.async false
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock raw shape)
open Flare.Focus.Path (state live)
open Binary (age parse Move elapsed)
open Dial.Seal (width radius order)

namespace Layout
variable (q : Layout)

def stepDate (k : Nat) := GuardBeacon.instant q.clock q.p q.w k
def tapDate (k : Nat) := q.pace*q.stepDate k
def tapSite (k : Nat) := q.clock.tap (k+1)+↑(q.tapDate k)
def pin (k : Nat) := run q.row (q.tapDate k) (q.tapSite k)

theorem direct (k : Nat) : q.pin k=(state q.p q.w k).tape.headD true :=
  GuardBeacon.rawHead q.clock k _

theorem reads (k : Nat) (a : live q.p q.w (k+1)) :
    let y := frame q.row (q.tapDate k)
    let s := state q.p q.w k
    (∀j w,GuardBeacon.parse q.clock (Fast.raw q.p).length y j w=true ↔ k=j ∧ w=s.tape) ∧
    q.pin k=s.tape.headD true ∧
    (∃d,0<d ∧ (∀v,GuardBeacon.Move q.clock (shape q.p) y v ↔ v=d) ∧
      q.tapDate k+q.pace*d=q.tapDate (k+1)) := by
  have t : live q.p q.w k := fun i l => a i (by omega)
  have m := (Binary.reaches (c:=q.clock) rfl t).2.2
  obtain ⟨d,h,w,e⟩ := GuardBeacon.advance q.clock q.loaded rfl a
  refine ⟨GuardBeacon.parsed _ m,q.direct k,d,h,w,?_⟩
  rw [tapDate,tapDate,←Nat.mul_add,stepDate,stepDate,e]

theorem increasing (k : Nat) (a : live q.p q.w (k+1)) : q.tapDate k<q.tapDate (k+1) := by
  obtain ⟨d,h,_,w⟩ := (q.reads k a).2.2
  rw [←w]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.two_pow_pos _) h)

end Layout

open Track.Latch (Emitter)

def digits (P v : Word) (j : Nat) := (state (Track.Latch.source P) (Weave.input v) j).tape.headD true
def bench (P v : Word) (n : Nat) :=
  mounted (digits P v) n (Track.Latch.source P) (Weave.input v)

variable {P v : Word} {H : Prop}

theorem mirrors (P v : Word) (n k : Nat) : (bench P v n).pin k=digits P v k :=
  (bench P v n).direct k

theorem safe (h : Emitter P v H) : Carillon.Feeds P v (digits P v) := by
  have g (j : Nat) : digits P v j=true ↔ Track.High (Track.Latch.initial P v) j := by
    change (iterateSource CTS.next (Track.Latch.initial P v) j).tape.headD true=true ↔ _
    have i := h.ongoing j
    rw [Track.High]
    cases z : (iterateSource CTS.next (Track.Latch.initial P v) j).tape with
    | nil => contradiction
    | cons b w => simp
  exact ⟨fun k => (g _).mp,fun k b _ => (g _).mpr b⟩

theorem active (h : Emitter P v H) (n k : Nat) :
    live (bench P v n).p (bench P v n).w k := fun i _ => h.ongoing i

theorem echo (P v : Word) (n t : Nat) :
    let q := bench P v n
    Carillon.listen q.row t ↔ ∃j,Carillon.hit q.pin j ∧ j+20<n ∧ t=Carillon.date j := by
  have a : (bench P v n).pin=digits P v := funext (mirrors P v n)
  dsimp only
  rw [a]
  exact heard _ _ _ _ t

end Rule30.Copper.Coda
