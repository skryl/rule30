import Rule30.DrumPitchLogicIntakeForest

/-! The first three live slots 0, 2 and 4 seed separate trees.
P ≥ 4 separates the first generation from those roots. Later
generations preserve the increasing three-child order. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Forest
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def marks (P : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | n+3 => P+9*marks P (n/3)+2+3*(n%3)
termination_by n => n
decreasing_by omega

theorem start (P : Nat) : marks P 0=0 ∧ marks P 1=2 ∧ marks P 2=4 := by simp [marks]

theorem address (P n : Nat) :
    marks P (n+3)=P+9*marks P (n/3)+2+3*(n%3) := by rw [marks]

theorem childrenAt (P n : Nat) (t : Fin 3) :
    marks P (child n t)=P+9*marks P n+Tree.outlet t := by
  rw [child,show 3*n+3+t.val=3*n+t.val+3 by omega,address,
    show (3*n+t.val)/3=n by omega,show (3*n+t.val)%3=t.val by omega,Tree.outlet]
  omega

theorem spacing (P : Nat) (hp : 4≤P) (n : Nat) : marks P n+2≤marks P (n+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain _ | _ | _ | n := n
    · rw [(start P).1,(start P).2.1];omega
    · rw [(start P).2.1,(start P).2.2];omega
    · rw [(start P).2.2,address P 0,show 0/3=0 by decide,(start P).1];omega
    rw [show n+1+1+1=n+3 by omega,show n+3+1=n+1+3 by omega,
      address P n,address P (n+1)]
    by_cases h : n%3=2
    · have z := ih (n/3) (by omega)
      rw [show (n+1)/3=n/3+1 by omega]
      omega
    rw [show (n+1)/3=n/3 by omega]
    omega

variable {P : Nat}

theorem order (hp : 4≤P) {m n : Nat} (l : m<n) : marks P m+2≤marks P n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have z := spacing P hp n
    by_cases e : m=n
    · exact e.symm ▸ z
    have t := ih (by omega)
    omega

theorem lower (hp : 4≤P) (n : Nat) : n≤marks P n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => have := spacing P hp n;omega

def chosen (P i : Nat) := (List.range (i+1)).any (fun n => marks P n==i)

theorem visits (hp : 4≤P) (i : Nat) : chosen P i=true ↔ ∃n,marks P n=i := by
  simp only [chosen,List.any_eq_true,List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨n,_,h⟩;exact ⟨n,h⟩
  rintro ⟨n,h⟩
  have l := lower hp n
  exact ⟨n,by omega,h⟩

theorem arrive (hp : 4≤P) (n : Nat) : chosen P (marks P n)=true :=
  (visits hp _).2 ⟨n,rfl⟩

theorem gap (hp : 4≤P) {n i : Nat} (l : marks P n<i) (h : i<marks P (n+1)) :
    chosen P i=false := by
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨m,t⟩ := (visits hp _).1 e
  by_cases z : n<m
  · by_cases a : m=n+1
    · subst m;omega
    have := order hp (show n+1<m by omega);omega
  by_cases a : m=n
  · subst m;omega
  have := order hp (show m<n by omega);omega

def schedule (P : Nat) (hp : 4≤P) : Delay.Schedule where
  live := chosen P
  first := by have z := arrive hp 0;rw [marks] at z;exact z
  spaced := by
    intro i
    by_cases e : chosen P i=true
    · obtain ⟨n,rfl⟩ := (visits hp _).1 e
      have z := spacing P hp n
      rw [gap hp (n:=n) (i:=marks P n+1) (by omega) (by omega),Bool.and_false]
    rw [Bool.eq_false_iff.mpr e,Bool.false_and]

def capped (P N : Nat) (hp : 4≤P) : Delay.Schedule where
  live := fun i => chosen P i && decide (i≤N)
  first := by have z := arrive hp 0;rw [marks] at z;simp [z]
  spaced := by
    intro i
    have h := (schedule P hp).spaced i
    change (chosen P i && chosen P (i+1))=false at h
    cases e : chosen P i <;> cases k : chosen P (i+1) <;> simp_all

def Through (p : Delay.Schedule) (P i : Nat) := ∀t,t≤i → p.live t=chosen P t

theorem Through.prefix {p : Delay.Schedule} {P i j : Nat} (a : Through p P i) (h : j≤i) :
    Through p P j := fun t l => a t (Nat.le_trans l h)

theorem cap_agrees (P N : Nat) (hp : 4≤P) : Through (capped P N hp) P N := by
  intro i small
  simp [capped,small]

theorem cap_cycle (P N : Nat) (hp : 4≤P) (i : Nat) (large : N+1≤i) :
    (capped P N hp).live (i+1)=(capped P N hp).live i := by
  simp [capped,show ¬i+1≤N by omega,show ¬i≤N by omega]

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Forest
