import Rule30.DoubleRelayBobbinTrackNineteenBits

/-! An arbitrary input on all but five sites. Only two bits of the five are live data. The three framing zeros make the first sample independent of the data. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Nineteen
open HiddenTile.Ivy.Fifo (Word)
open Weave (State)
set_option Elab.async false
variable {x y : Bool} {s : State} {w : Word} {t j n : Nat}

variable {r : Nat}

structure Layout (w : Word) (r : Nat) (a b : Bool) : Prop where
  size : w.length=2^r*9
  selected : ∀i<5,w[2^r*(2*i)]?=(input a b)[2*i]?

private theorem firstSweep (w : Word) (l : w.length=9) :
    iterateSource CTS.next (boundary P w) 180 = Weave.start (machine P).compile (true,thin w) := by
  have g := Timing.sweep_cost P w false (by decide)
  rw [l,if_neg (by decide)] at g
  change Weave.cost (machine P).compile (false,w)=180 at g
  rw [boundary,←g,Weave.step,Weave.Machine.exactly,halve,l]
  rfl

theorem initial (a : Layout w r x y) :
    ∃t,t+360=40*w.length ∧ iterateSource CTS.next (boundary P w) (t+180) =
      iterateSource CTS.next (start x y) 180 := by
  obtain ⟨v,_,l,e⟩ := down P w r 9 a.size
  have p : Stride.Expansion w v r := ⟨by rw [l];exact a.size,e,by omega⟩
  obtain ⟨t,d,g⟩ := Stride.folded (P:=P) (by decide) p
  have f : thin v=thin (input x y) := by
    apply List.ext_getElem?
    intro i
    by_cases b : i<5
    · rw [thin_at,e,a.selected i b,thin_at]
    rw [List.getElem?_eq_none (by rw [thin_length,l];omega),
      List.getElem?_eq_none (by rw [thin_length,show (input x y).length=9 from rfl];omega)]
  rw [l] at d
  refine ⟨t,by omega,?_⟩
  rw [Code.plus,g,firstSweep _ l,start,firstSweep _ rfl,f]

theorem same (a : Layout w r x y) (i d : Nat) :
    High (boundary P w) (Stride.date P w i+d) ↔ High (start x y) (date i+d) := by
  obtain ⟨t,p,q⟩ := initial a
  rw [High,High,show Stride.date P w i+d=t+180+(date i+d-180) by
    unfold Stride.date Stride.candidate date;rw [show P.length=19 from rfl];omega,
    Code.plus,q,←Code.plus,show 180+(date i+d-180)=date i+d by unfold date;omega]

theorem ends (a : Layout w r false false) : Ends (boundary P w) (40*w.length) := by
  obtain ⟨t,p,q⟩ := initial a
  have h : Ends (iterateSource CTS.next (start false false) 180) 180 := stopped.advance rfl
  rw [show 40*w.length=t+180+180 by omega]
  exact h.earlier q (by decide)

theorem decision (a : Layout w r x y) :
    Halts CTS.next CTS.halted (boundary P w) ↔ x=false ∧ y=false := by
  constructor
  · rintro ⟨k,e⟩
    obtain ⟨t,p,q⟩ := initial a
    apply (halts x y).mp
    refine ⟨180+k,?_⟩
    rw [Code.plus,←q,←Code.plus,Nat.add_comm,Code.plus]
    exact Timing.sticky e _
  rintro ⟨rfl,rfl⟩
  exact (ends a).terminal

end Rule30.DoubleRelay.Bobbin.Track.Nineteen
