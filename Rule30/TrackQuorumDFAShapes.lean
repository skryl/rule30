import Rule30.TrackQuorumDFACases

/-! Reindex all 120 possible descending trees by the twenty kernel-tested
representatives. Each entry supplies a destination tree and a permutation.
Verification checks every relabeling, including the zero exit. -/
namespace Rule30.TrackQuorum.DFA.Five
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def renames : List (Nat × V) := [
  (0,⟨1,2,3,4,5⟩), (1,⟨1,5,2,3,4⟩), (1,⟨1,2,5,3,4⟩), (2,⟨1,4,5,2,3⟩),
  (1,⟨2,1,5,3,4⟩), (4,⟨1,4,5,2,3⟩), (1,⟨1,2,3,5,4⟩), (2,⟨1,4,2,5,3⟩),
  (2,⟨1,2,4,5,3⟩), (5,⟨1,3,4,5,2⟩), (3,⟨1,2,5,4,3⟩), (7,⟨1,3,5,4,2⟩),
  (1,⟨2,1,3,5,4⟩), (4,⟨1,4,2,5,3⟩), (3,⟨1,2,4,5,3⟩), (7,⟨1,3,4,5,2⟩),
  (2,⟨2,1,4,5,3⟩), (9,⟨1,3,4,5,2⟩), (1,⟨2,3,1,5,4⟩), (3,⟨1,4,2,5,3⟩),
  (4,⟨1,2,4,5,3⟩), (7,⟨1,4,3,5,2⟩), (4,⟨2,1,4,5,3⟩), (10,⟨1,3,4,5,2⟩),
  (1,⟨1,2,3,4,5⟩), (2,⟨1,4,2,3,5⟩), (2,⟨1,2,4,3,5⟩), (5,⟨1,3,4,2,5⟩),
  (3,⟨1,2,5,3,4⟩), (7,⟨1,3,5,2,4⟩), (2,⟨1,2,3,4,5⟩), (5,⟨1,3,2,4,5⟩),
  (5,⟨1,2,3,4,5⟩), (11,⟨1,2,3,4,5⟩), (6,⟨1,2,5,3,4⟩), (12,⟨1,2,5,3,4⟩),
  (3,⟨1,2,3,5,4⟩), (7,⟨1,3,2,5,4⟩), (6,⟨1,2,3,5,4⟩), (12,⟨1,2,3,5,4⟩),
  (6,⟨2,1,3,4,5⟩), (13,⟨1,2,4,5,3⟩), (3,⟨1,3,2,5,4⟩), (6,⟨1,3,2,5,4⟩),
  (7,⟨1,2,3,5,4⟩), (12,⟨1,3,2,5,4⟩), (8,⟨2,1,3,5,4⟩), (15,⟨1,2,4,5,3⟩),
  (1,⟨2,1,3,4,5⟩), (4,⟨1,4,2,3,5⟩), (3,⟨1,2,4,3,5⟩), (7,⟨1,3,4,2,5⟩),
  (2,⟨2,1,4,3,5⟩), (9,⟨1,3,4,2,5⟩), (3,⟨1,2,3,4,5⟩), (7,⟨1,3,2,4,5⟩),
  (6,⟨1,2,3,4,5⟩), (12,⟨1,2,3,4,5⟩), (6,⟨2,1,3,5,4⟩), (13,⟨1,2,4,3,5⟩),
  (2,⟨2,1,3,4,5⟩), (9,⟨1,3,2,4,5⟩), (6,⟨2,1,5,3,4⟩), (13,⟨1,2,3,4,5⟩),
  (5,⟨2,1,3,4,5⟩), (16,⟨1,2,3,4,5⟩), (3,⟨3,1,2,5,4⟩), (8,⟨1,3,2,4,5⟩),
  (8,⟨1,2,3,5,4⟩), (14,⟨1,2,3,5,4⟩), (7,⟨2,1,3,5,4⟩), (17,⟨1,2,3,5,4⟩),
  (1,⟨2,3,1,4,5⟩), (3,⟨1,4,2,3,5⟩), (4,⟨1,2,4,3,5⟩), (7,⟨1,4,3,2,5⟩),
  (4,⟨2,1,4,3,5⟩), (10,⟨1,3,4,2,5⟩), (3,⟨1,3,2,4,5⟩), (6,⟨1,3,2,4,5⟩),
  (7,⟨1,2,3,4,5⟩), (12,⟨1,3,2,4,5⟩), (8,⟨2,1,3,4,5⟩), (15,⟨1,2,4,3,5⟩),
  (3,⟨3,1,2,4,5⟩), (8,⟨1,3,2,5,4⟩), (8,⟨1,2,3,4,5⟩), (14,⟨1,2,3,4,5⟩),
  (7,⟨2,1,3,4,5⟩), (17,⟨1,2,3,4,5⟩), (2,⟨2,3,1,4,5⟩), (6,⟨2,5,1,3,4⟩),
  (9,⟨1,2,3,4,5⟩), (13,⟨1,3,2,4,5⟩), (9,⟨2,1,3,4,5⟩), (18,⟨1,2,3,4,5⟩),
  (1,⟨2,3,4,1,5⟩), (3,⟨1,4,3,2,5⟩), (3,⟨1,3,4,2,5⟩), (6,⟨1,3,4,2,5⟩),
  (3,⟨3,1,4,2,5⟩), (8,⟨1,3,5,2,4⟩), (4,⟨1,2,3,4,5⟩), (7,⟨1,4,2,3,5⟩),
  (7,⟨1,2,4,3,5⟩), (12,⟨1,3,4,2,5⟩), (8,⟨1,2,4,3,5⟩), (14,⟨1,2,4,3,5⟩),
  (4,⟨2,1,3,4,5⟩), (10,⟨1,3,2,4,5⟩), (8,⟨2,1,4,3,5⟩), (15,⟨1,2,3,4,5⟩),
  (7,⟨2,1,4,3,5⟩), (17,⟨1,2,4,3,5⟩), (4,⟨2,3,1,4,5⟩), (8,⟨2,4,1,3,5⟩),
  (10,⟨1,2,3,4,5⟩), (15,⟨1,3,2,4,5⟩), (10,⟨2,1,3,4,5⟩), (19,⟨1,2,3,4,5⟩)]

def tree (n : Nat) : V := ⟨0,n%2,n/2%3,n/6%4,n/24⟩

def reindex (n : Nat) :=
  let t := renames[n]?.getD (0,⟨0,0,0,0,0⟩)
  (representatives[t.1]?.getD ⟨0,0,0,0,0⟩,t.2)

def names : List Nat := [1,2,3,4,5]

def verifies (p r z : V) :=
  decide (r∈representatives) &&
  names.all fun i =>
    decide (1≤z.atState i ∧ z.atState i≤5 ∧
      z.atState (p.atState i)=r.atState (z.atState i)) &&
    names.all fun j => decide (z.atState i=z.atState j → i=j)

theorem catalogue : ((List.range 120).all fun n =>
    verifies (tree n) (reindex n).1 (reindex n).2)=true := by decide +kernel

theorem labels {i : Nat} (a : Label i) : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by
  unfold Label at a
  omega

theorem named {i : Nat} (a : Label i) : i∈names := by
  simpa [names] using labels a

theorem rankTree (p : V) (a : ∀i,Label i → p.atState i<i) :
    ∃n,n<120 ∧ tree n=p := by
  have h₁ : p.a<1 := a 1 ⟨by decide,by decide⟩
  have h₂ : p.b<2 := a 2 ⟨by decide,by decide⟩
  have h₃ : p.c<3 := a 3 ⟨by decide,by decide⟩
  have h₄ : p.d<4 := a 4 ⟨by decide,by decide⟩
  have h₅ : p.e<5 := a 5 ⟨by decide,by decide⟩
  refine ⟨p.b+2*p.c+6*p.d+24*p.e,by omega,?_⟩
  cases p
  simp only [tree,V.mk.injEq] at *
  omega

theorem rename (p : V) (a : ∀i,Label i → p.atState i<i) :
    ∃r∈representatives,∃z : V,
      (∀i,Label i → Label (z.atState i)) ∧
      (∀i,Label i → z.atState (p.atState i)=r.atState (z.atState i)) ∧
      (∀i j,Label i → Label j → z.atState i=z.atState j → i=j) := by
  obtain ⟨n,l,rfl⟩ := rankTree p a
  have d := List.all_eq_true.mp catalogue n (List.mem_range.mpr l)
  simp only [verifies,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at d
  refine ⟨_,d.1,(reindex n).2,fun i h => ?_,fun i h => ?_,fun i j h g => ?_⟩
  · have b := (d.2 i (named h)).1
    exact ⟨b.1,b.2.1⟩
  · exact (d.2 i (named h)).1.2.2
  exact (d.2 i (named h)).2 j (named g)

end Rule30.TrackQuorum.DFA.Five
