import Rule30.DrumPitchLogicIntakeDelayAffine

/-! The ternary subtree of nine-way addresses. A node j sends
to P + 9j + 2, P + 9j + 5 and P + 9j + 8. The three address
families are disjoint and each depth has at least 3^n nodes. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Tree
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def chosen (P i : Nat) : Bool :=
  if i=0 then true
  else if P+2≤i ∧ (i-(P+2))%3=0 then chosen P ((i-(P+2))/9)
  else false
termination_by i
decreasing_by omega

theorem previous (P i : Nat) :
    chosen P i=true ↔ i=0 ∨ ∃j k,chosen P j=true ∧ k<3 ∧ i=P+9*j+2+3*k := by
  rw [chosen]
  split
  · exact ⟨fun _ => Or.inl (by assumption),fun _ => rfl⟩
  split
  · constructor
    · intro h;exact Or.inr ⟨_,(i-(P+2))%9/3,h,by omega,by omega⟩
    rintro (e | ⟨j,k,x,l,hj⟩)
    · omega
    rw [show (i-(P+2))/9=j by omega]
    exact x
  constructor
  · intro h;contradiction
  rintro (e | ⟨j,k,_,l,hj⟩) <;> omega

theorem first (P : Nat) : chosen P 0=true := (previous P 0).2 (Or.inl rfl)

theorem child {P j k : Nat} (h : chosen P j=true) (l : k<3) :
    chosen P (P+9*j+2+3*k)=true := (previous P _).2 (Or.inr ⟨j,k,h,l,rfl⟩)

theorem spaced (P i : Nat) : (chosen P i && chosen P (i+1))=false := by
  apply Bool.eq_false_iff.mpr
  intro b
  rw [Bool.and_eq_true,previous,previous] at b
  rcases b with ⟨x|⟨j,k,_,_,h⟩,y|⟨m,n,_,_,e⟩⟩ <;> omega

def schedule (P : Nat) : Delay.Schedule := ⟨chosen P,first P,spaced P⟩

def capped (P N : Nat) : Delay.Schedule where
  live := fun i => chosen P i && decide (i≤N)
  first := by simp [first]
  spaced := by
    intro i
    have h := spaced P i
    cases e : chosen P i <;> cases k : chosen P (i+1) <;> simp_all

theorem cap_agrees (P N i : Nat) (small : i≤N) : (capped P N).live i=chosen P i := by
  simp [capped,small]

theorem cap_cycle (P N i : Nat) (large : N+1≤i) :
    (capped P N).live (i+1)=(capped P N).live i := by
  simp [capped,show ¬i+1≤N by omega,show ¬i≤N by omega]

def node (P : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,r => P+9*node P n (r/3)+2+3*(r%3)

theorem present (P n r : Nat) : chosen P (node P n r)=true := by
  induction n generalizing r with
  | zero => exact first P
  | succ n ih => rw [node];exact child (ih (r/3)) (by omega)

theorem unique (P n : Nat) {r s : Nat} (a : r<3^n) (b : s<3^n)
    (h : node P n r=node P n s) : r=s := by
  induction n generalizing r s with
  | zero => rw [Nat.pow_zero] at a b;omega
  | succ n ih =>
    rw [node,node] at h
    rw [Nat.pow_succ] at a b
    have l : node P n (r/3)=node P n (s/3) := by omega
    have e := ih (r:=r/3) (s:=s/3) (by omega) (by omega) l
    omega

def rightEdge (P : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => P+9*rightEdge P n+8

theorem gap (P n : Nat) :
    n≤rightEdge P n ∧ chosen P (rightEdge P n)=true ∧
    ∀t,0<t → t≤n+1 → chosen P (rightEdge P n+t)=false := by
  induction n with
  | zero =>
    refine ⟨Nat.le_refl _,first P,?_⟩
    intro t l h
    have e := spaced P 0
    rw [first,Bool.true_and] at e
    rw [show t=1 by omega]
    exact e
  | succ n ih =>
    rw [rightEdge]
    have z := ih.1
    refine ⟨by omega,child (k:=2) ih.2.1 (by decide),?_⟩
    intro t l h
    apply Bool.eq_false_iff.mpr
    intro e
    obtain r | ⟨j,k,b,hk,d⟩ := (previous P _).1 e
    · omega
    have f := ih.2.2 (j-rightEdge P n) (by omega) (by omega)
    rw [show rightEdge P n+(j-rightEdge P n)=j by omega,b] at f
    contradiction

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Tree
