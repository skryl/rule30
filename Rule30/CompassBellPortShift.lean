import Rule30.CompassBellPortPrefix

/-!
When a ray flips at the period of its right neighbors, its own
return is at twice that period. A zero on the ray selects the
even pass. The comparison detecting a flip works at any age.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Port.Lane
open Ruler (frame)
open Transit.Stride (Repeat)

def view (c : Lane) (y : Row) : Lane := ⟨c.a,c.p,y⟩

def lower (d : Lane) : Lane :=
  d.drop.view (if d.x (d.a-1) then frame d.x d.p else d.x)

def find (d : Lane) : Lane :=
  if d.grows then if d.lower.grows then d.lower.lower else d.lower else d

variable {c : Lane} {y : Row} {t : Nat}

theorem observed (r : c.Ready) (same : ∀ i≥c.a, y i=c.x i) (t : Nat) :
    (c.view (frame y t)).grows=c.grows := by
  have rep := repeat_under r.1 (fun i hi => (same i hi).symm)
  have f := rep.diff (c.a-1) (by omega) t
  rw [Transit.Stride.diff,Transit.Stride.diff,Nat.zero_add,Ruler.origin,Ruler.add] at f
  exact f.trans (grows_eq same _)

theorem even_pass (rep : Repeat y c.p c.a)
    (flip : (frame y c.p (c.a-1) ^^ y (c.a-1))=true)
    (blank : y (c.a-1)=false) (dt : c.p ∣ t) (dark : frame y t (c.a-1)=false) :
    c.p+c.p ∣ t := by
  obtain ⟨k,rfl⟩ := dt
  by_cases o : k%2=0
  · refine ⟨k/2,?_⟩
    rw [Nat.add_mul,←Nat.mul_add,show k/2+k/2=k by omega]
  have m := rep.twice.multiple (k/2)
  have u := m.later c.p (c.a-1) (Int.le_refl _)
  rw [Nat.add_mul,←Nat.mul_add,Nat.add_comm c.p _,←Nat.mul_succ,show (k/2+k/2).succ=k by omega] at u
  rw [←u,dark,blank] at flip
  contradiction

theorem pass (h : c.Ready) (g : c.grows=true)
    (pre : ∀ i≥c.a-1, y i=c.x i) (d : c.p ∣ t) :
    ∃ u, c.drop.p ∣ u ∧ (c.view (frame y t)).lower=c.drop.view (frame y u) := by
  have top : ∀ i≥c.a, c.x i=y i := fun i hi => (pre i (by omega)).symm
  have rep := repeat_under h.1 top
  have blank := (pre (c.a-1) (Int.le_refl _)).trans (h.2.2 _ (by omega))
  have f := (grows_eq top c.p).symm.trans g
  by_cases onBit : frame y t (c.a-1)=true
  · refine ⟨t+c.p,even_pass rep f blank (Nat.dvd_add d (Nat.dvd_refl _)) ?_,?_⟩
    · have a := rep.diff (c.a-1) (by omega) t
      rw [Transit.Stride.diff,Transit.Stride.diff,Nat.zero_add,Ruler.origin,f,onBit] at a
      cases v : frame y (t+c.p) (c.a-1) <;> simp [v] at *
    rw [lower,Ruler.add]
    dsimp only [view]
    rw [if_pos onBit]
    rfl
  refine ⟨t,even_pass rep f blank d (Bool.eq_false_iff.mpr onBit),?_⟩
  rw [lower]
  dsimp only [view]
  rw [if_neg onBit]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Bell.Port.Lane
