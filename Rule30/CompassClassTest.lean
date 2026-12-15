import Rule30.CompassClassLanguage

/-!
A finite inspection of the two unmarked appendants determines
whether their mark language admits a deterministic input DFA.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Class

open Triad
open Plan (Target)

def check (T : Table) (a b : P) :=
  let w := T.rule b
  decide (T.rule a=[] ∧ T.move a≠0 ∧
    w=List.replicate w.length (w.headD 0) ∧ w.length%3≠0 ∧
    (w.length=1 ∨ T.move b=0))

theorem detects (T : Table) (a b : P) (v : Active a b) :
    check T a b=true ↔ Exception T a b := by
  simp only [check,decide_eq_true_eq]
  constructor
  · rintro ⟨e,d,g,f,h⟩
    exact ⟨v,e,d,_,_,g,f,h⟩
  rintro ⟨_,e,d,k,r,g,f,h⟩
  refine ⟨e,d,?_⟩
  rw [g,List.length_replicate]
  cases k with
  | zero => contradiction
  | succ k =>
    rw [List.replicate_succ,List.headD_cons]
    exact ⟨rfl,f,h⟩

def regularTest (t : Target) (h : t.prog.size=3) :=
  !(check (table t h) 0 1 || check (table t h) 1 0)

theorem casesHard (T : Table) :
    Hard T ↔ check T 0 1=true ∨ check T 1 0=true := by
  have v : Active 0 1 := by unfold Active;decide
  rw [detects _ _ _ v,detects _ _ _ (flip v)]
  constructor
  · rintro ⟨a,b,g⟩
    have k := g.1
    rcases choose _ _ _ v k.1 with rfl|rfl <;>
      rcases choose _ _ _ v k.2.1 with rfl|rfl
    · exact False.elim (k.2.2 rfl)
    · exact .inl g
    · exact .inr g
    exact False.elim (k.2.2 rfl)
  exact fun g => g.elim (fun e => ⟨_,_,e⟩) (fun e => ⟨_,_,e⟩)

theorem classification (t : Target) (h : t.prog.size=3) :
    regularTest t h=true ↔ Regular (language t) := by
  rw [regularTest,dichotomy t h,casesHard,←Bool.or_eq_true]
  cases check (table t h) 0 1 <;> cases check (table t h) 1 0 <;> decide


def By (t : Target) (k : Nat) := ∀ w, language t w →
  ∃ n≤k, t.reports (iterateSource t.advance (t.start w) n)

theorem short (t : Target) (h : t.prog.size=3) (f : Regular (language t)) :
    By t 12 := by
  intro w g
  rw [language,←t.source_start,t.reach_iff,allPasses t h] at g
  obtain ⟨n,r⟩ := g
  obtain ⟨i,v⟩ := earliest r
  have y := v.before (Nat.le_refl i)
  rw [Nat.sub_self,First] at y
  exact ⟨i,ordinary ((dichotomy t h).mp f) v,(hits t h _ _).mpr y⟩

theorem complete (t : Target) (h : t.prog.size=3) {k : Nat} (f : By t k) :
    Regular (language t) := by
  apply (dichotomy t h).mpr
  rintro ⟨a,b,v,e,d,j,r,u,m,g⟩
  let R : Recipe (table t h) := ⟨a,b,j,r,v,e,d,u,m,g⟩
  have z : k<k+1 := by omega
  obtain ⟨n,le,p⟩ := f _ (separated t h R _ _ z)
  rw [hits t h,inputState] at p
  have y := (R.mismatch R.start z).before (by omega : n≤k+1)
  rw [show k+1-n=k-n+1 by omega,First] at y
  exact y.1 p

theorem boundedIff (t : Target) (h : t.prog.size=3) :
    Regular (language t) ↔ ∃ k, By t k :=
  ⟨fun g => ⟨12,short t h g⟩,fun ⟨_,g⟩ => complete t h g⟩

end Rule30.Rotor.Front.Pair.Compass.Class
