import Rule30.ForwardLoomRetryFault

/-! Every erasure of a transmitted packet cancels exactly one
missing high. No spatial marker survives the erasure or appears
elsewhere. No timing assumption is made about the fault pattern. -/
namespace Rule30.ForwardLoom.Retry
open Bobbin
open HiddenTile.Holly.Home.Nine

variable {x y : Row} {p e : Gate} {k d t : Nat} {i j : Mode}

theorem divide (t : Nat) : ∃k r,t=stride*k+r ∧ r<stride :=
  ⟨_,_,(Nat.div_add_mod t stride).symm,Nat.mod_lt t (by decide)⟩

theorem Loaded.cancel (g : Loaded x d p i) (a : Faults d p e)
    (h : Loaded y d p j) (w : Live j) (t : Nat) :
    trial x e t sensor≠run y t sensor ↔ missing d (available p e) i t := by
  obtain ⟨k,r,rfl,l⟩ := divide t
  rw [g.trace a h w k l]
  split
  · rename_i z
    apply iff_of_false (by simp)
    rintro ⟨m,q,b,_⟩
    have u : m=k := by unfold stride at l q;omega
    simp [available,u,z] at b
  rename_i z
  rw [g.loss h w]
  constructor
  · rintro ⟨m,q,b,v⟩
    have u : m=k := by unfold stride at l q;omega
    subst m
    exact ⟨k,q,by simp [available,b,z],v⟩
  rintro ⟨m,q,b,v⟩
  exact ⟨m,q,(Bool.and_eq_true_iff.mp b).1,v⟩

theorem Loaded.change (g : Loaded x d p i) (a : Faults d p e) (t : Nat) :
    trial x e t sensor≠run x t sensor ↔
      ∃k,t=stride*k+1438 ∧ e k=true ∧ packet (run x (stride*k)) := by
  obtain ⟨k,r,rfl,l⟩ := divide t
  have h := installed d p .x
  rw [g.trace a h (Or.inl rfl) k l,ne_comm]
  split
  · rename_i z
    rw [g.loss h (Or.inl rfl)]
    constructor
    · rintro ⟨m,q,_,v⟩
      have u : m=k := by unfold stride at l q;omega
      subst m
      exact ⟨k,q,z,(g.sends k).mpr v⟩
    rintro ⟨m,q,b,v⟩
    exact ⟨m,q,(a m b).1,(g.sends m).mp v⟩
  rename_i z
  apply iff_of_false (by simp)
  rintro ⟨m,q,b,_⟩
  exact z (by rwa [show k=m by unfold stride at l q;omega])

theorem Loaded.spatial (g : Loaded x d p i) (a : Faults d p e) (t : Nat) :
    detector.fires (trial x e t) ↔ dates d (available p e) i t := by
  obtain ⟨k,r,rfl,l⟩ := divide t
  have q := g.recurrent a k
  rw [slot x e k l,sentRow,erase]
  split
  · rename_i v
    rw [(signal q).mp v.2] at q
    apply iff_of_false (muted q (a k v.1).1 l).2
    rintro ⟨m,u,b,_⟩
    have z : m=k := by unfold stride at l u;omega
    simp [available,z,v.1] at b
  rename_i v
  rw [Seven.commonDetector q (g.after k),←run_add,(g.alarm _).2]
  constructor
  · rintro ⟨m,u,b,w⟩
    have z : m=k := by unfold stride at l u;omega
    subst m
    have c := (g.attempts a k).mpr ((g.sends k).mpr w)
    exact ⟨k,u,by simp [available,b,show ¬e k=true from fun e => v ⟨e,c⟩],w⟩
  rintro ⟨m,u,b,w⟩
  exact ⟨m,u,(Bool.and_eq_true_iff.mp b).1,w⟩

end Rule30.ForwardLoom.Retry
