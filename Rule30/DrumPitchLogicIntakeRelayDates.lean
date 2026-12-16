import Rule30.DrumPitchLogicIntakeRelayRoute

/-! The three chains start at slots 0, 2, 4. Every later visit
is a return to the same chain under j ↦ P + 9j + 8. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Relay
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def dates (P : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | n+3 => P+9*dates P n+8

theorem step (P n : Nat) : dates P n+2≤dates P (n+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain _ | _ | _ | n := n
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · rw [dates,dates,dates];omega
    have h := ih n (by omega)
    rw [show n+1+1+1=n+3 by omega,show n+3+1=n+1+3 by omega,dates,dates]
    omega

theorem order {P m n : Nat} (l : m<n) : dates P m+2≤dates P n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have z := step P n
    by_cases e : m=n
    · exact e.symm ▸ z
    have t := ih (by omega)
    omega

theorem lower (P n : Nat) : n≤dates P n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => have := step P n;omega

def chosen (P i : Nat) := (List.range (i+1)).any (fun n => dates P n==i)

theorem visits (P i : Nat) : chosen P i=true ↔ ∃n,dates P n=i := by
  simp only [chosen,List.any_eq_true,List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨n,_,h⟩;exact ⟨n,h⟩
  rintro ⟨n,h⟩
  have l := lower P n
  exact ⟨n,by omega,h⟩

theorem arrive (P n : Nat) : chosen P (dates P n)=true :=
  (visits P _).2 ⟨n,rfl⟩

theorem gap {P n i : Nat} (l : dates P n<i) (h : i<dates P (n+1)) :
    chosen P i=false := by
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨m,t⟩ := (visits _ _).1 e
  by_cases z : n<m
  · by_cases a : m=n+1
    · subst m;omega
    have := order (P:=P) (show n+1<m by omega);omega
  by_cases a : m=n
  · subst m;omega
  have := order (P:=P) (show m<n by omega);omega

def schedule (P : Nat) : Delay.Schedule where
  live := chosen P
  first := arrive P 0
  spaced := by
    intro i
    by_cases e : chosen P i=true
    · obtain ⟨n,rfl⟩ := (visits _ _).1 e
      have z := step P n
      rw [gap (n:=n) (i:=dates P n+1) (by omega) (by omega),Bool.and_false]
    rw [Bool.eq_false_iff.mpr e,Bool.false_and]

def capped (P N : Nat) : Delay.Schedule where
  live := fun i => chosen P i && decide (i≤N)
  first := by simp [show chosen P 0=true from arrive P 0]
  spaced := by
    intro i
    have h := (schedule P).spaced i
    change (chosen P i && chosen P (i+1))=false at h
    cases e : chosen P i <;> cases k : chosen P (i+1) <;> simp_all

theorem cap_agrees (P N i : Nat) (small : i≤N) : (capped P N).live i=chosen P i := by
  simp [capped,small]

theorem cap_cycle (P N i : Nat) (large : N+1≤i) :
    (capped P N).live (i+1)=(capped P N).live i := by
  simp [capped,show ¬i+1≤N by omega,show ¬i≤N by omega]

def Through (p : Delay.Schedule) (P i : Nat) := ∀t,t≤i → p.live t=chosen P t

theorem Through.prefix {p : Delay.Schedule} {P i j : Nat} (a : Through p P i) (h : j≤i) :
    Through p P j := fun t l => a t (Nat.le_trans l h)

theorem leg {p : Delay.Schedule} {P n : Nat} (a : Through p P (dates P (n+1))) :
    Leg p (dates P n) (dates P (n+1)) := by
  have l := step P n
  refine ⟨(a _ (by omega)).trans (arrive P n),(a _ (Nat.le_refl _)).trans (arrive P _),
    by omega,?_⟩
  intro k v w
  exact (a k (by omega)).trans (gap v w)

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Relay
