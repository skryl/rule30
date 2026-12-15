import Rule30.CompassTrimSeparate

/-!
Finite encodings of products and three-way tables. The state
spaces below are explicit types with injective integer codes.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Class

open Triad

def Bounded (X : Type) :=
  ∃ k : Nat, ∃ code : X → Nat, (∀ i, code i<k) ∧ ∀ i j, code i=code j → i=j

def Regular (L : List Bool → Prop) :=
  ∃ X : Type, Bounded X ∧ ∃ first : X, ∃ read : X → Bool → X,
    ∃ answer : X → Bool, ∀ w, answer (w.foldl read first)=true ↔ L w

theorem color : Bounded P :=
  ⟨3,Fin.val,fun i => i.isLt,fun _ _ h => Fin.ext h⟩

theorem bit : Bounded Bool :=
  ⟨2,Bool.toNat,by decide,by decide⟩

theorem trivialState : Bounded Unit :=
  ⟨1,fun _ => 0,fun _ => Nat.zero_lt_one,fun i j _ => by cases i;cases j;rfl⟩

theorem pack (a b i j k : Nat) (u : a<k) (v : b<k)
    (g : a+k*i=b+k*j) : a=b ∧ i=j := by
  rcases Nat.lt_trichotomy i j with z|z|z
  · have f := Nat.mul_le_mul_left k (show i+1≤j from z)
    rw [Nat.mul_succ] at f
    omega
  · subst j;omega
  have f := Nat.mul_le_mul_left k (show j+1≤i from z)
  rw [Nat.mul_succ] at f
  omega

theorem Bounded.product {X Y : Type} (x : Bounded X) (y : Bounded Y) : Bounded (X × Y) := by
  obtain ⟨m,f,b,u⟩ := x
  obtain ⟨n,g,c,v⟩ := y
  refine ⟨m*n,fun z => f z.1+m*g z.2,?_,?_⟩
  · intro z
    have h := Nat.mul_le_mul_left m (show g z.2+1≤n from c _)
    rw [Nat.mul_succ] at h
    have := b z.1
    dsimp only
    omega
  intro z z' e
  obtain ⟨r,t⟩ := pack _ _ _ _ _ (b _) (b _) e
  exact Prod.ext (u _ _ r) (v _ _ t)

theorem Bounded.thrice {X : Type} (s : Bounded X) : Bounded (P → X) := by
  obtain ⟨m,f,b,u⟩ := s.product (s.product s)
  refine ⟨m,fun q => f (q 0,q 1,q 2),fun _ => b _,?_⟩
  intro q r e
  have t : (q 0,q 1,q 2)=(r 0,r 1,r 2) := u _ _ e
  simp only [Prod.mk.injEq] at t
  funext i
  rcases (by decide : ∀ i : P, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact t.1
  · exact t.2.1
  exact t.2.2

theorem unavailable {L : List Bool → Prop} {u v : Nat → List Bool}
    (h : ∀ n, ¬L (u n++v n)) (g : ∀ n m, n<m → L (u n++v m)) : ¬Regular L := by
  rintro ⟨X,⟨k,f,b,t⟩,first,read,answer,ok⟩
  let state := fun n => (u n).foldl read first
  have apart (n m : Nat) (v1 : n<m) (e : state n=state m) : False := by
    have y := (ok _).mpr (g n m v1)
    rw [List.foldl_append] at y
    apply h m
    apply (ok _).mp
    rw [List.foldl_append]
    exact (congrArg (fun i => answer ((v m).foldl read i)) e).symm.trans y
  suffices k+1≤k by omega
  apply numbers (fun n => f (state n)) _ _ (fun _ _ => b _)
  intro i j _ _ e
  have eq : state i=state j := t _ _ e
  rcases Nat.lt_trichotomy i j with p|p|p
  · exact False.elim (apart i j p eq)
  · exact p
  exact False.elim (apart j i p eq.symm)

end Rule30.Rotor.Front.Pair.Compass.Class
