import Rule30.LampStopShuttleLink

/-!
Every subset of tickets can be changed at the input row or the
first generated row. This identifies the dependence of all observed
slots through epoch two on raw input and generated marks. No claim
about the later trit controls under such a comparison is needed.
-/
namespace Rule30.LampStop.Shuttle
open Packet TritLatch TrackSpool DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2200000

def Seen (y : Row) (m k e : Nat) (w : Word) :=
  ∀ i b,w[i]?=some b → slice y m (k+i) e=message e b ∧ y (port m (k+i) e+186)=true

variable {x y : Row} {m k j e : Nat} {w : Word}

theorem Seen.slots (h : Seen y m k e w) :
    pickup y m k e w.length=w.flatMap (message e) := by
  induction w generalizing k with
  | nil => rfl
  | cons b w ih =>
    have z : Seen y m (k+1) e w := by
      intro i a s
      rw [show k+1+i=k+(i+1) by omega]
      exact h _ a (by simpa using s)
    rw [List.length_cons,pickup,show slice y m k e=message e b from (h 0 b rfl).1,ih z,List.flatMap_cons]

theorem Seen.epoch (bs : Word) (h : Seen y m 0 e (stream bs)) (he : e≤2) :
    projection y m bs.length e=Code.epoch (source bs) e := by
  have u : phase y m e=true := (h 0 true rfl).2
  rw [projection,u,←length,h.slots]
  rcases show e=0 ∨ e=1 ∨ e=2 by omega with rfl|rfl|rfl
  · rfl
  · rw [first,primary,count]
    rfl
  rw [second,secondary,count]
  rfl

theorem changed (bs cs : Word) (q : bs.length=cs.length)
    (h : Ready x m 0 (stream bs)) (l : j≤1) (r : j≤e) (s : e≤2) :
    let y := patch (run x (age j)) m j (stream cs)
    projection (run y (age e-age j)) m cs.length e=Code.epoch (source cs) e := by
  apply Seen.epoch _ _ s
  intro i b f
  have a := (List.getElem?_eq_some_iff.mp f).choose
  have d : i<(stream bs).length := by rw [length,q,←length];exact a
  have p := h i _ (List.getElem?_eq_getElem d)
  rw [Nat.zero_add] at p ⊢
  exact replaced p f l r s

theorem route (bs cs : Word) (q : bs.length=cs.length) (l : j≤1) :
    let m := width bs.length
    let x := run (code.row bs) (age j)
    let y := patch x m j (stream cs)
    (∀ i,y i≠x i ↔ ∃ k a,i=pin m k j ∧ (stream cs)[k]?=some a ∧ x i≠a) ∧
    (∀ e,j≤e → e≤2 → projection (run y (age e-age j)) m cs.length e=
      iterateSource CTS.next (source cs) (Code.elapsed (source cs) e)) := by
  refine ⟨exactly _ _ _ _,?_⟩
  intro e r s
  rw [Code.source]
  exact changed _ _ q (ready bs) l r s

end Rule30.LampStop.Shuttle
