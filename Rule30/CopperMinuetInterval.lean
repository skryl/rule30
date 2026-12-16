import Rule30.CopperMinuetPair
import Rule30.DoubleRelayBobbinTrackLatchBellGap

/-! The two-gap criterion works with no phase input. On the universal Script table each gap is tested solely for residue one modulo seven. This is an external command stream, with no stationarity assumption. -/
namespace Rule30.Copper.Minuet
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Track.Latch (machine Emitter initial seed)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned tick weight)


def PulsePair (f : Nat → Nat) (j : Nat) :=
  TrackClock.gap f j%7=1 ∧ TrackClock.gap f (j+20)%7=1

def Half (P v : Word) (j : Nat) :=
  ∃p,iterateSource CTS.next (initial P v) j=Weave.start (machine P).compile (p,[false])

variable {P v : Word} {H : Prop} {j : Nat} {b : Bool}

private theorem select (r : Nat) (a : r<8) :
    (4*(1+weight r))%7=1 ↔ r=0 ∨ r=1 ∨ r=4 := by
  have all : ∀i : Fin 8,(4*(1+weight i.val))%7=1 ↔ i.val=0 ∨ i.val=1 ∨ i.val=4 := by decide
  exact all ⟨r,a⟩

theorem qualified (t : Tuned P) (h : Emitter P v H) (b : Bool) (j : Nat) :
    TrackClock.gap (trace P v b) j%7=1 ↔ High (initial P v) j ∧ (j%8=0 ∨ j%8=1 ∨ j%8=4) := by
  obtain ⟨p,q⟩ := tick t h b j
  by_cases z : High (initial P v) j
  · rw [p z,select _ (by omega),and_iff_right z]
  rw [q z]
  simp [z]

theorem witness (h : Emitter P v H) :
    Half P v j ↔ (j%4=0 ∧ High (initial P v) j ∧ High (initial P v) (j+20)) := by
  constructor
  · rintro ⟨p,a⟩
    have d := Track.Latch.Clock.phase h j
    rw [a] at d
    change (Weave.slot p).val=j%8 at d
    refine ⟨by cases p <;> simp [Weave.slot] at d <;> omega,?_⟩
    rw [High,High,Code.plus,a,Track.Latch.half]
    exact ⟨rfl,rfl⟩
  rintro ⟨e,x,y⟩
  have l : v≠[] := fun eq => h.ongoing 0 ((Weave.empty v).mpr eq)
  exact exact_pair (P:=P) (s:=(false,v)) l e ⟨x,y⟩

theorem interval (t : Tuned P) (h : Emitter P v H) (b : Bool) (j : Nat) :
    PulsePair (trace P v b) j ↔ Half P v j := by
  rw [PulsePair,qualified t h,qualified t h,witness h]
  constructor
  · rintro ⟨⟨x,r⟩,y,s⟩
    exact ⟨by omega,x,y⟩
  rintro ⟨e,x,y⟩
  exact ⟨⟨x,by omega⟩,y,by omega⟩

theorem half_sound (h : Emitter P v H) (a : Half P v j) : H := by
  obtain ⟨p,e⟩ := a
  cases p
  · exact h.explicit.mp ⟨j,Track.Latch.sample _ e⟩
  apply h.explicit.mp
  refine ⟨j+20,Track.Latch.sample P ?_⟩
  rw [Code.plus,e,Track.Latch.half]
  rfl

theorem next_half (a : Half P v j) : Half P v (j+20) := by
  obtain ⟨p,e⟩ := a
  exact ⟨!p,by rw [Code.plus,e,Track.Latch.half]⟩

theorem cadence (t : Tuned P) (h : Emitter P v H) (p : PulsePair (trace P v b) j)
    (k : Nat) : PulsePair (trace P v b) (j+20*k) := by
  rw [interval t h] at p ⊢
  induction k with
  | zero => exact p
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact next_half ih

end Rule30.Copper.Minuet
