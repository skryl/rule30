import Rule30.CompassClassStore

/-!
Replace each color by a group of M copies. For a stationary
monochrome productive color, all members of a group produce
identically. A group of the deleting color only advances phase.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Class

open Triad

def stretch (M : Nat) (w : Word) := w.flatMap (List.replicate M)

def shrink (T : Table) (b r : P) (M : Nat) : Table where
  move i := Trim.advance (T.move i) M
  rule i := if i=b then [r] else []

variable {T : Table} {a b p q r : P} {k M N : Nat} {w : Word}

theorem reset (d : P) (n : Nat) : Trim.advance d (n+3)=Trim.advance d n := by
  rw [Trim.advance,Trim.advance,Trim.advance]
  exact (by decide : ∀ p q : P, p+(p+(p+q))=q) _ _

theorem period (d : P) (n : Nat) : Trim.advance d n=Trim.advance d (n%3) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n<3
    · rw [Nat.mod_eq_of_lt h]
    obtain ⟨m,rfl⟩ : ∃ m, n=m+3 := ⟨n-3,by omega⟩
    rw [reset,ih m (by omega),show (m+3)%3=m%3 by omega]

theorem reaches (d : P) (g : d≠0) (h : M%3≠0) : Trim.advance d M≠0 := by
  rw [period]
  rcases (show M%3=1 ∨ M%3=2 by omega) with t|t <;> rw [t]
  · rwa [Trim.advance,Trim.advance,addZero]
  rw [Trim.advance,Trim.advance,Trim.advance,addZero]
  exact (by decide : ∀ i : P, i≠0 → i+i≠0) _ g

theorem unit (w : Word) : stretch 1 w=w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (List.cons a) ih

theorem safe (h : 0<M) : Clear (stretch M w) ↔ Clear w := by
  simp [Clear,stretch,Nat.ne_of_gt h]

theorem sameEnd (T : Table) (p a : P) (M : Nat) :
    Triad.finish T p (List.replicate M a)=p+Trim.advance (T.move a) M := by
  induction M generalizing p with
  | zero => exact (addZero _).symm
  | succ n ih => rw [List.replicate_succ,Triad.finish,ih,Trim.advance,shift]

theorem plus (a : P) (m n : Nat) :
    List.replicate m a++List.replicate n a=List.replicate (m+n) a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,List.cons_append,ih]

theorem stationary (g : T.rule b=List.replicate k r)
    (u : M=1 ∨ T.move b=0) (p : P) :
    out T p (List.replicate M b)=List.replicate (M*k) (p+r) := by
  rcases u with rfl|u
  · simp [out,child,g]
  induction M with
  | zero => simp [out]
  | succ M ih =>
    rw [List.replicate_succ,out,u,addZero,ih,child,g,List.map_replicate,plus,Nat.succ_mul,
      Nat.add_comm]

theorem group (v : Active a b) (e : T.rule a=[]) (g : T.rule b=List.replicate k r)
    (u : M=1 ∨ T.move b=0) (c : Clear w) (p : P) :
    Triad.finish T p (stretch M w)=Triad.finish (shrink T b r M) p w ∧
    out T p (stretch M w)=stretch (M*k) (out (shrink T b r M) p w) := by
  induction w generalizing p with
  | nil => exact ⟨rfl,rfl⟩
  | cons i w ih =>
    rw [one] at c
    have z := ih c.2 (p+Trim.advance (T.move i) M)
    have y : stretch M (i::w)=List.replicate M i++stretch M w := rfl
    rw [y,finishJoin,outJoin,sameEnd,z.1,z.2,Triad.finish,out]
    refine ⟨rfl,?_⟩
    have t : out T p (List.replicate M i)=stretch (M*k) (child (shrink T b r M) p i) := by
      rcases choose _ _ _ v c.1 with h|h
      · subst i
        rw [vanish e (fun j t => (List.mem_replicate.mp t).2)]
        simp [stretch,child,shrink,v.2.2]
      subst i
      rw [stationary g u]
      simp [stretch,child,shrink]
    rw [t]
    simp only [stretch,List.flatMap_append]
    rfl

end Rule30.Rotor.Front.Pair.Compass.Class
