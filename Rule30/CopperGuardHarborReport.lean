import Rule30.CopperGuardHarborClock

/-! The fixed sensor reads every tick. In every ten-tick block
the first adjacent zeros identify an actual five-cell decision.
The same law also specifies all later hits and perpetual silence. -/
namespace Rule30.Copper.GuardHarbor
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick.Decade (ground packed clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x : Row} {a : Int} {d p t s : Nat}


def gate (x : Row) (k : Nat) := plate (run x (10*k)) 0
def Quiet (x : Row) := ∀t,¬Pair x 1 t
def Misses (x : Row) (k : Nat) := ∀j<k,gate x j=19
def First (x : Row) (k : Nat) := Misses x k ∧ gate x k≠19

private theorem book : ∀v : Fin 32,v.val%4=3 →
    ((trace v.val).testBit 0=true ∧ 0<band v.val) ∧
    (∀i : Fin 10,0<i.val →
      ((trace v.val).testBit (i.val-1)=false ∧ (trace v.val).testBit i.val=false ↔
        band v.val≤i.val)) := by decide +kernel

theorem lower (v : Nat) : 0<band v := by unfold band;repeat' first | omega | split
theorem length (v : Nat) : band v<10 ↔ v≠19 := by unfold band;repeat' first | omega | split

theorem Boot.report (h : Boot x) (k i : Nat) (l : i<10) :
    Pair x 1 (10*k+i) ↔ band (gate x k)≤i := by
  have q := h.every k
  obtain ⟨⟨u,b⟩,s⟩ := book ⟨gate x k,short _ 1 5⟩ q.2
  dsimp only at u b s
  by_cases y : i=0
  · subst i
    rw [Pair,run_add,q.tone (by decide)]
    rw [show (trace (plate (run x (10*k)) 0)).testBit 0=true from u]
    simp [Nat.not_le.mpr b]
  rw [Pair,show 10*k+i-1=10*k+(i-1) by omega,run_add,run_add,
    q.tone (by omega),q.tone (by omega),and_iff_right (by omega : 0<10*k+i)]
  exact s ⟨i,l⟩ (show 0<i by omega)

theorem Boot.eventual (h : Boot x) :
    (∃t,Pair x 1 t) ↔ ∃k,gate x k≠19 := by
  constructor
  · rintro ⟨i,s⟩
    have d : Pair x 1 (10*(i/10)+i%10) := by rwa [show 10*(i/10)+i%10=i by omega]
    have a := (h.report _ _ (by omega)).mp d
    exact ⟨_,(length _).mp (Nat.lt_of_le_of_lt a (by omega))⟩
  rintro ⟨k,e⟩
  exact ⟨_,(h.report k _ ((length _).mpr e)).mpr (Nat.le_refl _)⟩

theorem Boot.quiet (h : Boot x) : Quiet x ↔ ∀k,gate x k=19 := by
  constructor
  · intro q k
    exact Classical.byContradiction fun e =>
      (h.eventual.mpr ⟨k,e⟩).elim fun _ t => q _ t
  intro r t w
  obtain ⟨k,e⟩ := h.eventual.mp ⟨t,w⟩
  exact e (r k)

theorem Boot.shift (h : Boot x) {k : Nat} (f : First x k) :
    FirstPair x 1 (10*k+band (gate x k)) := by
  have r := (length _).mpr f.2
  refine ⟨(h.report k _ r).mpr (Nat.le_refl _),?_⟩
  intro i l u
  rw [show i=10*(i/10)+i%10 by omega] at u
  have b := (h.report _ _ (by omega)).mp u
  by_cases w : i/10=k
  · rw [w] at b
    omega
  exact (length _).mp (Nat.lt_of_le_of_lt b (by omega)) (f.1 _ (by omega))

theorem Boot.first (h : Boot x) :
    FirstPair x 1 t ↔ ∃k,First x k ∧ t=10*k+band (gate x k) := by
  constructor
  · intro f
    obtain ⟨k,i,l,r⟩ : ∃k i,i<10 ∧ t=10*k+i := ⟨t/10,t%10,by omega,by omega⟩
    subst t
    have q := (h.report _ _ l).mp f.1
    have u : First x k := by
      refine ⟨?_,(length _).mp (by omega)⟩
      intro j v
      apply Classical.byContradiction
      intro e
      have a := (length (gate x j)).mpr e
      exact f.2 _ (by omega) ((h.report j _ a).mpr (Nat.le_refl _))
    refine ⟨k,u,?_⟩
    have v := Nat.le_of_not_gt fun e => f.2 _ e (h.shift u).1
    omega
  rintro ⟨k,q,rfl⟩
  exact h.shift q

end Rule30.Copper.GuardHarbor
