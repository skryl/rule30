import Rule30.TransitPinBound

/-!
At every accepted layout there is a common positive duration for all
programs. The construction restores all spacers, whatever their values.
The duration proof uses the finite enumeration of all controlled actions.
-/
namespace Rule30.Controlled.Exact.Lift.Pins
open Arithmetic
open Transit (Word Equivalent)
open Transit.Clock (equal_residue modulus bound)
open Transit.Synchrony (Request Free restrict_mod)
open Codes (indexWord index_all countBits)

private def request (m : Nat) (w : Word) : Request :=
  ⟨m,w,0,Transit.zero,0,Transit.zero⟩

private theorem limit (m r : Nat) :
    ∃ N, ∀ i, i<r → (indexWord m i).length % modulus m = 0 →
      ∀ t, N≤t → t % modulus m=0 → Free (request m (indexWord m i)) t := by
  induction r with
  | zero => exact ⟨0,fun _ lt => by omega⟩
  | succ r ih =>
    obtain ⟨a,q⟩ := ih
    obtain ⟨b,h⟩ := Transit.Clock.eventual (request m (indexWord m r))
    refine ⟨a+b,fun i lt z t hi d => ?_⟩
    by_cases e : i=r
    · subst i
      exact (h t (by omega)).mpr (d.trans z.symm)
    exact q i (by omega) z t (by omega) d

/-- One clock for the entire family of flat tables at a fixed width. -/
theorem common (m : Nat) :
    ∃ t, 0<t ∧ ∀ f : Transform, Unitriangular f → Flat m f →
      ∃ w : Word, w.length=t ∧ Same m (scan w) f := by
  obtain ⟨N,h⟩ := limit m (2^(countBits m))
  let t := modulus m * (N+1)
  have pos : 0 < modulus m := Nat.pow_pos (by decide)
  have le : N+1≤t := Nat.le_mul_of_pos_left _ pos
  refine ⟨t,by omega,?_⟩
  intro f u d
  obtain ⟨v,q,g⟩ := (classification u).mp ((flat_iff u).mp d)
  obtain ⟨i,lt,e⟩ := index_all m v
  have z : (indexWord m i).length % modulus m = 0 := by
    rw [equal_residue e,modulus,restrict_mod q (bound m),Nat.zero_mod]
  obtain ⟨w,len,a⟩ := h i lt z t (by omega) (by simp [t])
  exact ⟨w,len,fun x j hj => (a x j hj).trans ((e x j hj).trans (g x j hj))⟩

def Strong (m : Nat) (b : Tape) :=
  ∃ t, 0<t ∧ ∀ a, Commands m b a →
    ∃ w : Word, w.length=t ∧
      ∀ x k, Agree m (iterate (scan w) k x) (iterate (table m b a) k x)

variable {m : Nat} {b : Tape}

theorem strong (p : Fits m b) : Strong m b := by
  obtain ⟨t,pos,h⟩ := common m
  refine ⟨t,pos,fun a d => ?_⟩
  obtain ⟨w,l,e⟩ := h _ (table_tri d) (table_flat p d)
  exact ⟨w,l,fun x k => e.iter (packet _) _ _⟩

theorem Strong.weak (s : Strong m b) : Weak m b := by
  obtain ⟨t,_,h⟩ := s
  refine ⟨t,fun a d => ?_⟩
  obtain ⟨w,l,e⟩ := h a d
  refine ⟨w,b,l,fun x _ i lt hi => ?_⟩
  have r : scan w x i = table m b a x i := e x 1 i lt
  rw [r,table,if_pos (And.intro lt hi)]

theorem weak_iff : Weak m b ↔ Fits m b :=
  ⟨Weak.necessary,fun p => (strong p).weak⟩

theorem strong_iff : Strong m b ↔ Fits m b :=
  ⟨fun s => s.weak.necessary,strong⟩

end Rule30.Controlled.Exact.Lift.Pins
