import Rule30.ForwardLoomHistoryLayout

/-! Even after a first alarm, complete rows at arbitrary ordinary
times determine both operands, the tag bit and elapsed time. -/
namespace Rule30.SparseTag.History
open Rotor.Front.Pair.Compass.Queue.Flare
open ForwardLoom.Duel (Layout)
open Sync (template ticks)

variable {m n i j u v : Nat} {b c : Bool}

def snapshot (m n : Nat) (b : Bool) (t : Nat) := run (start m n b) t

theorem equalDigits (h : snapshot m n b u=snapshot i j c v) (k : Nat)
    (a : k≤Duel.address (Duel.size m n)) (d : k≤Duel.address (Duel.size i j)) :
    key (Duel.size m n) m%2^k=key (Duel.size i j) i%2^k := by
  rw [snapshot,snapshot,installed,installed] at h
  exact Layout.tags _ _ h a d (offset m n) (offset i j) (calibration m n b a) (calibration i j c d)

theorem sameLength (h : snapshot m n b u=snapshot i j c v) :
    Duel.size m n=Duel.size i j := by
  rcases Nat.lt_trichotomy (Duel.size m n) (Duel.size i j) with a|a|a
  · exact False.elim (ForwardLoom.History.longer a (equalDigits h (Duel.size m n+2)
      (by dsimp [Duel.address];omega) (by dsimp [Duel.address];omega)))
  · exact a
  exact False.elim (ForwardLoom.History.longer a (equalDigits h.symm (Duel.size i j+2)
    (by dsimp [Duel.address];omega) (by dsimp [Duel.address];omega)))

theorem sameOperands (h : snapshot m n b u=snapshot i j c v) : m=i ∧ n=j := by
  have l := sameLength h
  have e := equalDigits h (Duel.address (Duel.size m n)) (Nat.le_refl _) (by rw [l];omega)
  rw [←l] at e
  have f : m=i := ForwardLoom.History.count (N:=Duel.size m n)
    (by dsimp [Duel.size];omega) (by dsimp [Duel.size];omega)
    (by rw [l];dsimp [Duel.size];omega) e
  exact ⟨f,by dsimp [Duel.size] at l;omega⟩

theorem level (m n : Nat) (b : Bool) :
    snapshot m n b (ticks (Duel.size m n)) (plan m n).tap=(plan m n).sense ↔ b=true := by
  rw [snapshot,installed]
  change run _ (plan m n).ticks _=_ ↔ _
  rw [(plan m n).seenAt b (aligned m n b) (enough m n)]
  exact (plan m n).level b

theorem unique (h : snapshot m n b u=snapshot i j c v) : m=i ∧ n=j ∧ b=c ∧ u=v := by
  obtain ⟨rfl,rfl⟩ := sameOperands h
  have t : u=v := by
    rw [snapshot,snapshot,installed,installed] at h
    have g := Layout.displacement _ _ h
    omega
  subst v
  have a : start m n b=start m n c := by
    apply Classical.byContradiction
    intro e
    apply run_ne_of_bounded (r:=(plan m n).left+↑(plan m n).width) e _ u h
    intro r hr
    rw [installed,installed,Layout.blank _ _ _ (by omega),Layout.blank _ _ _ (by omega)]
  refine ⟨rfl,rfl,Bool.eq_iff_iff.mpr ?_,rfl⟩
  rw [←level m n b,←level m n c,snapshot,snapshot,a]

end Rule30.SparseTag.History
