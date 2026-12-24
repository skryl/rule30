import Rule30.QueueDialFreshContact

/-! After contact, the new side supplies its own deletion timer. One pulse for a high, three for a low. No pulse has to travel from the abandoned marker. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fresh
open Pulse (Word)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
local notation "meter" => Portico.unit
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 800000

namespace Entry
variable (p : CTS.Program) (w : Word)

theorem atHalf (m s j k : Nat) (l : Wake.size p w≤s)
    (a : -↑(m+1:Nat)=(meter p w).tap j) (f : ∃v,s=2^j*(2*v+1)) (d : Nat) :
    Wake.wait p w m s (k+1) d ↔ d=2^j+2^(j+1)*k := by
  have first : 2^(j+1) ∣ s+2^j := by
    obtain ⟨v,rfl⟩ := f
    refine ⟨v+1,?_⟩
    rw [Nat.pow_succ,Nat.mul_assoc,←Nat.mul_succ]
    congr 1
  have one : Wake.ring p w m s (2^j) := by
    rw [Wake.one p w _ _ _ l,a,Cursor.template (meter p w) rfl]
    exact ⟨Nat.two_pow_pos _,Nat.pow_le_pow_right (by decide) (by omega),first⟩
  have only (u : Nat) : Wake.ring p w m s u ↔ u=2^j := by
    constructor
    · intro g
      rcases Nat.lt_trichotomy u (2^j) with h|h|h
      · exact False.elim (one.2.2 _ g.1 h g.2.1)
      · exact h
      exact False.elim (g.2.2 _ one.1 h one.2.1)
    rintro rfl;exact one
  have all (u : Nat) : Wake.wait p w m (s+2^j) k u ↔ u=2^(j+1)*k := by
    rw [Wake.counted p w _ _ _ _ (by omega),a,Cursor.pulses (meter p w) rfl _ _ _ _ first]
  rw [Wake.wait]
  constructor
  · rintro ⟨u,v,g,h,rfl⟩
    obtain rfl := (only u).mp g
    rw [(all v).mp h]
  intro g
  exact ⟨_,_,one,(all _).mpr rfl,g⟩

def beats (b : Bool) := if b then 1 else 3

theorem pop (n : Nat) (b : Bool) (v : Word) (e : flow p w n=b::v) (d : Nat) :
    Wake.wait p w (mark p w (n+1)) (Gauge.age p w n) (beats b) d ↔
      d=Gauge.front p w n*(10-2*b.toNat) := by
  let j := rank p w (n+1)
  have s : ∃x,Gauge.age p w n=2^j*(2*x+1) := by
    unfold j
    rw [Gauge.age,e,place p w n b v e]
    exact odd (Gauge.rank p w n) b v
  have g (k : Nat) := atHalf p w _ _ _ k (Wake.entry p w n) (pin p w (n+1)) s d
  have r := place p w n b v e
  cases b
  · change Wake.wait _ _ _ _ (2+1) _ ↔ _
    rw [g 2,r,arrival,if_neg (by decide),Gauge.front,Nat.pow_succ _ (Gauge.rank p w n+1),
      Nat.pow_succ _ (Gauge.rank p w n)]
    simp;omega
  change Wake.wait _ _ _ _ (0+1) _ ↔ _
  rw [g 0,r,arrival,if_pos rfl,Gauge.front,Nat.pow_add _ (Gauge.rank p w n) 3]
  simp

end Entry

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Fresh
