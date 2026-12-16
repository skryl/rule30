import Rule30.QueueVetoCrossRead

/-! A complete classification of delayed parses seen on the
interval from the pin to the header. The empty tape has the same
projection as a leading one. Outside this projection, actual
commands have unique parses on the full binary test. -/
namespace Rule30.QueueVeto.Compare
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Tower.Sentry.Canal hiding First first
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Bobbin (rate socket program speed rpm)
open CyclicScan
set_option maxRecDepth 8192
namespace Board
variable (b : Board)

theorem address {w u : Word} {m t k : Nat} {x : Row}
    (l : b.tick w≤t) (h : ∀i>b.pin, x i=frame b.line t i) (p : b.Delayed w m x t k u) :
    k=b.index := by
  obtain ⟨y,q,e,g⟩ := p
  have eq (j : Nat) (a : j≤k) (d : j≤b.index) :
      frame (b.trial k u) (t-b.tick w) (b.baseClock.tap j)=
      frame (b.trial b.index (b.tape w)) (t-b.tick w) (b.baseClock.tap j) := by
    have r : b.pin<b.baseClock.tap j :=
      b.baseClock.decreasing (show j<b.index+1 by omega)
    have v := b.baseClock.decreasing (show j<k+1 by omega)
    have f : b.baseClock.tap j≤(b.clock w).d := by
      rw [←b.tap_eq w]
      unfold Clock.tap;omega
    rw [b.passed l,←b.trialExact q e _ _ (Int.le_of_lt v),g _ (Int.le_of_lt r) f,h _ r]
  rcases Nat.lt_trichotomy k b.index with a|a|a
  · exact False.elim (b.trialRank k b.index a u (b.tape w) _ (eq k (by omega) (by omega)))
  · exact a
  exact False.elim (b.trialRank b.index k a (b.tape w) u _ (eq b.index (by omega) (by omega)).symm)

namespace Matches
variable {b} {w : Word} (g : b.Matches w)
include g

theorem projectionAt {t : Nat} {x : Row} (l : b.tick w≤t)
    (h : ∀i>b.pin, x i=frame b.line t i) (m k : Nat) (u : Word) :
    b.Delayed w m x t k u ↔
      k=b.index ∧ (x b.pin=frame b.line t b.pin ↔ u.headD true=b.good) := by
  have r := g.contrast u l
  constructor
  · intro p
    obtain rfl := (b.address l h p).symm
    have a : b.pin≤(b.clock w).d := by
      rw [pin,←b.tap_eq w]
      unfold Clock.tap;omega
    rw [←(b.delayed.mp p) _ (Int.le_refl _) a]
    exact ⟨rfl,r.1⟩
  rintro ⟨rfl',a⟩
  rw [rfl',b.delayed]
  intro i hi _
  by_cases d : b.pin=i
  · rw [←d]
    have q := r.1.trans a.symm
    cases v : frame b.line t b.pin <;> simp [v] at q <;> exact q
  rw [r.2 _ (by omega),h _ (by omega)]

theorem clean {t : Nat} (l : b.tick w≤t) (m k : Nat) (u : Word) :
    b.Delayed w m (b.view (run b.row) t) t k u ↔ k=b.index ∧ u.headD true=b.good := by
  rw [g.projectionAt (x:=b.view (run b.row) t) l (fun i _ => b.physical _ _) m k u,view,physical]
  simp

theorem cut {t : Nat} (l : b.visit≤t) (m k : Nat) (u : Word) :
    b.Delayed w m (b.view b.veto t) t k u ↔ k=b.index ∧ u.headD true≠b.good := by
  have a := g.interval
  have d : Rightmost (b.view b.veto t) (frame b.line t) b.pin := b.displaced _ _ l
  rw [g.projectionAt (by omega : b.tick w≤t) d.2 m k u]
  simp [d.1]

theorem original {t : Nat} (l : b.tick w≤t) :
    b.Delayed w (Queue.Fast.raw program).length (b.view (run b.row) t)
      t b.index (b.tape w) := by
  obtain ⟨v,h⟩ := g.front
  rw [g.clean l,h]
  exact ⟨rfl,rfl⟩

theorem rejected {t : Nat} (l : b.visit≤t) (m k : Nat) (v : Word) :
    ¬b.Delayed w m (b.view b.veto t) t k (b.good::v) := by
  rw [g.cut l]
  exact fun a => a.2 rfl

end Matches
end Board
end Rule30.QueueVeto.Compare
