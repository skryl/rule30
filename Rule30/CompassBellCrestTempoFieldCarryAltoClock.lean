import Rule30.CompassBellCrestTempoFieldCarryAltoBreak

/-! Short lists of raw temporal words sample the stationary oscillator without being given an input length, selector or clock. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Routing.Op (LeftEq Pins)
open Fir (view)
open Lilt (pulse)


def window := period+24
def Match (r : Nat → Row) (t : Nat) (a : Bool) (p : Nat) :=
  ∀i,i≤window → Ping.atSite r (t+i)=beat a ((p+i)%14)
def lock (r : Nat → Row) (t : Nat) (a : Bool) (p : Nat) :=
  window≤t ∧ Match r (t-window) a ((p+9)%14)
def origin (n : Nat) := Recur.anchor n+55+window

variable {r : Nat → Row} {a s : Bool} {n t p : Nat}

set_option maxHeartbeats 3000000 in
theorem distinct (a b : Bool) : ∀p q : Fin 14,
    (∀i : Fin 14,beat a ((p.val+i.val)%14)=beat b ((q.val+i.val)%14)) →
    a=b ∧ p.val=q.val := by
  cases a <;> cases b <;> decide +kernel

theorem End.pattern (h : End r n s) (l : Recur.anchor n+55≤t) :
    Match r t s (phase (t-Recur.anchor n)) := by
  intro i _
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show Recur.anchor n≤t by omega)
  rw [Nat.add_assoc,h.atSite,h.1.stable (by omega)]
  apply congrArg (beat s)
  unfold phase;omega

theorem Covered.pattern (h : Covered r n s) (l : p<14) :
    Match r t a p ↔ Recur.anchor n+55≤t ∧ a=s ∧ p=phase (t-Recur.anchor n) := by
  constructor
  · intro g
    have b : Recur.anchor n+55≤t := by
      apply Nat.le_of_not_gt
      intro z
      obtain ⟨u,v,w,d⟩ := h.dense (t:=t) (by omega)
      apply d
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le v
      rw [Nat.add_assoc,g _ (by unfold window;omega),g _ (by unfold window;omega),
        show (p+(j+14))%14=(p+j)%14 by omega]
    refine ⟨b,distinct a s ⟨p,l⟩ ⟨_,by omega⟩ ?_⟩
    intro i
    exact (g i.val (by unfold window period;omega)).symm.trans (h.2.pattern b i.val (by unfold window period;omega))
  rintro ⟨b,c,d⟩
  rw [c,d]
  exact h.2.pattern b

theorem Covered.lock (h : Covered r n s) (l : p<14) :
    lock r t a p ↔ origin n≤t ∧ a=s ∧ p=phase (t-Recur.anchor n) := by
  rw [Alto.lock,h.pattern (by omega)]
  unfold origin phase window period
  constructor
  · rintro ⟨q,b,c,d⟩
    exact ⟨by omega,c,by omega⟩
  rintro ⟨q,rfl,d⟩
  exact ⟨by omega,by omega,rfl,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Alto
