import Rule30.CompassBellPortTap

/-!
The program occupies only rays which stay put when the rays on
their right return. Consequently the initial value at every carry
tap is zero, even under an arbitrary permanent record.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Port
open Transit.Stride (Repeat)
open Ruler (frame)
open Pulse (Word)

namespace Lane

def Kept (c : Lane) :=
  c.Ready ∧ (∀ t, Repeat c.x t c.a → c.p ∣ t) ∧
  ∀ i, c.a≤i → i< -12 → c.x i=true →
    ∀ t, Repeat c.x t (i+1) → frame c.x t i=c.x i

variable {c : Lane}

theorem Kept.drop (h : c.Kept) (g : c.grows=true) : c.drop.Kept := by
  refine ⟨h.1.drop,?_,?_⟩
  · intro t r
    change Repeat c.x t (c.a-1) at r
    have e := h.1.2.2 (c.a-1) (by omega)
    exact even_pass h.1.1 g e (h.2.1 t (r.shrink (by omega)))
      ((r _ (Int.le_refl _)).trans e)
  intro i _ u v
  have e : c.a≤i := by
    by_cases r : c.a≤i
    · exact r
    change c.x i=true at v
    rw [h.1.2.2 _ (by omega)] at v
    contradiction
  exact h.2.2 i e u v

theorem Kept.slot (h : c.Kept) : c.slot.Kept := by
  rw [Lane.slot]
  split
  · rename_i e
    split
    · exact (h.drop e).drop ‹_›
    exact h.drop e
  exact h

theorem Kept.put (h : c.Kept) (b : Bool) : (c.put b).Kept := by
  have q := h.slot
  have a : (c.put b).a=c.slot.a-1 := rfl
  have s (i : Int) (l : i≥c.slot.a) : (c.put b).x i=c.slot.x i :=
    (c.put_keeps b i l).trans (congrFun (slot_row c).symm i)
  have m (t : Nat) (r : Repeat (c.put b).x t c.slot.a) :
      (c.put b).p ∣ t := q.2.1 t (repeat_under r s)
  refine ⟨h.1.put b,fun t r => m t (r.shrink (by omega)),?_⟩
  intro i lo u v t r
  by_cases j : c.slot.a≤i
  · rw [Ruler.same s t _ j,s i j]
    exact q.2.2 _ j u ((s i j).symm.trans v) t
      (repeat_under r (fun k hk => s k (by omega)))
  have z := m t (r.shrink (by omega))
  obtain ⟨k,rfl⟩ := z
  exact (h.1.put b).1.multiple k i lo

theorem Kept.write (h : c.Kept) (d : Word) : (c.write d).Kept := by
  induction d generalizing c with
  | nil => exact h
  | cons b d ih => exact ih (h.put b)

end Lane

theorem stored (d : Word) : (board d).Kept := by
  have g : base.Kept := by
    refine ⟨ready,?_,fun i l u => ?_⟩
    · intro t h
      exact (Bridge.phase t).mp ((Bridge.closed (by decide : 12≤12)).mpr h)
    change -12≤i at l
    omega
  exact (g.write d).put true

theorem under (d : Word) (k : Nat) : tap d k< -12 := by
  have h := (carry d k).1
  by_cases c : tap d k< -12
  · exact c
  rw [screenAt _ _ _ (by omega),Bridge.reset.multiple _ _ (by omega),
    upper _ _ (by omega)] at h
  contradiction

theorem tap_zero (d : Word) (k : Nat) : master d (tap d k)=false := by
  have h := carry d k
  by_cases a : (board d).a≤tap d k
  · rw [←Bool.not_eq_true]
    intro v
    exact h.1 ((stored d).2.2 _ a (under d k) v _ (fun i hi => h.2 i (by omega)))
  exact (made d).2.2 _ (by omega)

def raw (d : Word) (k : Nat) (x : Row) :=
  guard x && decide (∀ i : Fin k, x (tap d i.val)=false)

theorem raw_iff (d : Word) (k t : Nat) :
    raw d k (frame (master d) t)=true ↔ 416*2^k ∣ t := by
  rw [raw,Bool.and_eq_true,guard_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨a,v⟩
    have h : now d (frame (master d) t) k=0 := by
      rw [now,timestamp,Nat.mod_eq_zero_of_dvd a,passes,timestamp,Nat.mod_eq_zero_of_dvd a,
        (carry d).unique (m:=0) (Nat.two_pow_pos k) ?_]
      intro i hi
      simp only [Transit.Front.sample,Nat.mul_zero,Nat.add_zero,Ruler.origin,
        Nat.zero_add,tap_zero]
      exact (v ⟨i,hi⟩).symm
    rw [now_value] at h
    exact Nat.dvd_of_mod_eq_zero h
  rintro ⟨q,rfl⟩
  refine ⟨⟨2^k*q,Nat.mul_assoc ..⟩,?_⟩
  intro i
  have a := (carry d).right k 0 q ((carry d).earlier i.isLt)
  rw [Nat.zero_add,Ruler.origin,tap_zero] at a
  exact a

end Rule30.Rotor.Front.Pair.Compass.Bell.Port
