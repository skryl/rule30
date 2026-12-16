import Rule30.QueueVetoCrossCut

/-! Compare the clean orbit and the single diagnostic veto at
all live command dates after the selected command. The command
counter used here is that of the clean orbit, and is not an
assumption that the edited orbit remains a queue simulation. -/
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

theorem actual (w : Word) (i : Nat) :
    b.view (run b.row) (commandAt w i)=(b.clock w).row (stamp w i) := by
  funext j
  exact b.moving _ _ _

theorem authentic {w : Word} {i : Nat} (h : live program w i)
    (k : Nat) (v : Word) :
    parse (b.clock w) (Queue.Fast.raw program).length
      (b.view (run b.row) (commandAt w i)) k v=true ↔
        i=k ∧ v=(current w i).tape := by
  obtain ⟨_,a,l⟩ := Queue.Binary.reaches (b.initialAge w) h
  rw [actual]
  exact Queue.Binary.parsed _ a l _ _

theorem afterVisit {w : Word} {i : Nat}
    (f : b.visit≤commandAt w (b.index+1)) (l : b.index<i) (h : live program w i) :
    b.visit≤commandAt w i := by
  rcases Nat.eq_or_lt_of_le (show b.index+1≤i from l) with a|a
  · rwa [←a]
  exact Nat.le_trans f (Nat.le_of_lt (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left
    (Queue.Binary.earlier (b.table w) (b.initialAge w) h a) _) speed))

theorem invalid {w : Word} {i : Nat}
    (f : b.visit≤commandAt w (b.index+1)) (l : b.index<i) (h : live program w i)
    (m : Nat) (v : Word) :
    ¬parse (b.clock w) m (b.view b.veto (commandAt w i)) i v=true := by
  intro p
  have z := b.later l h (b.afterVisit f l h) p
  omega

theorem aliasRank {w : Word} {i k m : Nat} {v : Word}
    (f : b.visit≤commandAt w (b.index+1)) (l : b.index+1<i) (h : live program w i)
    (p : parse (b.clock w) m (b.view b.veto (commandAt w i)) k v=true) :
    k=b.index+1 := by
  have z := b.later (by omega) h (b.afterVisit f (by omega) h) p
  omega

namespace Matches
variable {b} {w : Word} (g : b.Matches w)
include g

theorem seam (f : b.visit≤commandAt w (b.index+1)) :
    let t := commandAt w (b.index+1)
    (∀ m k v,parse (b.clock w) m (b.view b.veto t) k v=true → b.index+1<k) ∧
    (∀ i,b.index<i → live program w i →
      ∀ m v,¬parse (b.clock w) m (b.view b.veto (commandAt w i)) i v=true) := by
  refine ⟨?_,fun _ l h => b.invalid f l h⟩
  intro m k v p
  have z := b.later (Nat.lt_succ_self _) g.active f p
  omega

theorem paired (q : b.good=true) :
    Watched.Control.First b.row b.due ∧
    (∀t, ¬Watched.alarm.fires (b.veto t)) ∧
    (∀t,b.visit≤t → ∀ m k u,
      (b.Delayed w m (b.view (run b.row) t) t k u ↔ k=b.index ∧ u.headD true=true) ∧
      (b.Delayed w m (b.view b.veto t) t k u ↔ k=b.index ∧ u.headD true=false)) := by
  refine ⟨b.report q,b.suppressed,?_⟩
  intro t l m k u
  have := g.interval
  rw [g.clean (by omega : b.tick w≤t),g.cut l,q]
  simp

end Matches
end Board
end Rule30.QueueVeto.Compare
