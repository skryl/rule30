import Rule30.CompassBellApertureSevenSoundPortRivetAbacusFront

/-! On every active history the last three ticks before the
first entrance 01 constitute a valid Reef command. Earlier
edits are entirely covered by the intact-clock invariant. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Abacus
open Compass.Pulse (Word)
open Tally (Data unequal)

def contact (m : Nat) := reach m+26
def periods (m : Nat) := 129*span m

structure Trigger (y : Nat → Row) (m : Nat) : Prop where
  before : ∀t<first m,Lower (y t) 0 (8+t)
  law : ∀i,y (contact m+i)=run (y (contact m)) i
  front : y (contact m) 1=false
  entrance : Canal.First (y (contact m)) 0 3

variable {x : Row} {p : Data} {w : Word} {m t : Nat} {f : Flips} {y : Nat → Row}

theorem Install.trigger (h : Install x p w) (v : Good w.length)
    (q : parity (unequal p) f (w.length+1)=true) :
    Trigger (movie x w.length f) w.length := by
  have z := (h.armed v f (Nat.le_refl w.length)).signal (f w.length)
  rw [←parity,q] at z
  change Sends (chosenRow x w.length f w.length) (place w.length w.length) at z
  have a := (z 0).1
  rw [(last v).2,Int.natCast_zero,Int.mul_zero,Int.sub_zero] at a
  have u : contact w.length=request w.length w.length+155 := by
    have r := (last v).1
    unfold contact;omega
  refine ⟨fun _ r=>h.guard v (.inl r),?_,by rw [u,after v];exact h.front v q,?_⟩
  · intro i
    rw [u,Nat.add_assoc,after v,after v,←run_add]
  rw [u,after v]
  refine ⟨by rw [←run_add];exact a.1,fun i l=>?_⟩
  rw [←run_add]
  exact a.2 _ (by omega)

theorem Trigger.ready (h : Trigger y m) : Reef.Ready (y (contact m)) := by
  have a : Lower (y (contact m)) 0 8 := by
    apply (h.before (contact m) (by unfold contact first;omega)).phase
    unfold contact reach;omega
  have q := h.front
  have u : run (y (contact m)) 3 1=true := h.entrance.1.2
  rw [Reef.logic a q,Reef.sense] at u
  refine ⟨a,q,fun z=>?_⟩
  simpa [z] using u

theorem Trigger.loss (h : Trigger y m) : Reef.Loss (y (contact m)) 0 :=
  h.ready.loss (h.ready.receives.mp h.entrance)

theorem Trigger.shift (h : Trigger y m) (l : 4≤t) :
    Meter.Thirteen.alarm y (contact m+t) ↔
      Meter.Thirteen.alarm (run (y (contact m))) t := by
  simp only [Meter.Thirteen.alarm,show contact m+t-4=contact m+(t-4) by omega,
    show contact m+t-3=contact m+(t-3) by omega,
    show contact m+t-2=contact m+(t-2) by omega,
    show contact m+t-1=contact m+(t-1) by omega,h.law,l,show 4≤contact m+t by omega]

theorem Trigger.ring (h : Trigger y m) : Tally.Ring y (periods m) := by
  have a : 30+13*periods m=first m := by unfold first periods reach;omega
  have b : 26+13*periods m=contact m := by unfold contact periods reach;omega
  have c : 30+13*periods m=contact m+4 := by omega
  have d : 49+13*periods m=contact m+23 := by omega
  have e := h.ready.vertical h.loss
  refine ⟨fun _ r=>Reef.shape (h.before _ (by omega)),by rw [b];exact h.loss.request,
    by rw [c,h.law];exact h.loss.marker,by rw [c,h.law];exact h.loss.low,
    ⟨by dsimp only;rw [c,h.law];exact h.loss.fires,
      fun i r=>(Reef.shape (h.before i (by omega))).silent⟩,
    ⟨?_,?_⟩,by rw [d,h.law];exact e.2⟩
  · rw [d,h.shift (by decide)];exact e.1.1
  intro i l
  by_cases q : i<first m
  · exact Reef.dormant (fun _ r=>h.before _ (by omega) 11)
  obtain ⟨s,rfl⟩ : ∃s : Nat,i=contact m+s := ⟨i-contact m,by omega⟩
  rw [h.shift (by omega)]
  exact e.1.2 _ (by omega)

theorem Install.verdict (h : Install x p w) (v : Good w.length) (f : Flips) :
    Tally.Verdict (movie x w.length f) (periods w.length) (parity (unequal p) f (w.length+1)) := by
  cases g : parity (unequal p) f (w.length+1) with
  | true => exact (h.trigger v g).ring
  | false =>
    change Tally.Rest _
    intro i
    exact ⟨Reef.shape (h.guard v (.inr g)),Reef.dormant (fun _ _=>h.guard v (.inr g) 11)⟩

end Abacus

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
