import Rule30.DrumPitchLogicIntakeForkSchedule

/-! Two answer-independent lists of candidate dates. At each depth,
the branch starting with phase one is earlier. Exactly one of the
two candidates will receive a high signal on a given orbit. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Fork
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def phaseAt (w : Bool) : Nat → Bool
  | 0 => w
  | n+1 => !phaseAt w n

def date (P : Nat) (w : Bool) : Nat → Nat
  | 0 => 0
  | n+1 => P+9*date P w n+digit (phaseAt w n)

def marks (P : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => date P (i%2==0) (i/2+1)

def visit (w : Bool) : Nat → Nat
  | 0 => 0
  | n+1 => 2*n+(if w then 1 else 2)

theorem bounds (q : Bool) : 5≤digit q ∧ digit q≤8 := by cases q <;> decide

theorem advances (P : Nat) (w : Bool) (n : Nat) : date P w n<date P w (n+1) := by
  have z := bounds (phaseAt w n)
  rw [date];omega

theorem diverge (P n : Nat) : date P true (n+1)+3≤date P false (n+1) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have a := bounds (phaseAt true (n+1))
    have b := bounds (phaseAt false (n+1))
    rw [date,show date P false (n+1+1)=P+9*date P false (n+1)+digit (phaseAt false (n+1)) by rfl]
    omega

theorem across (P n : Nat) : date P false n+2≤date P true (n+1) := by
  induction n with
  | zero => rw [date,date,date,phaseAt,digit,if_pos rfl];omega
  | succ n ih =>
    have a := bounds (phaseAt true (n+1))
    have b := bounds (phaseAt false n)
    rw [date,date]
    omega

theorem early (P n : Nat) : marks P (2*n+1)=date P true (n+1) := by
  rw [marks,show 2*n%2=0 by omega,show 2*n/2=n by omega];rfl

theorem late (P n : Nat) : marks P (2*n+2)=date P false (n+1) := by
  rw [marks,show (2*n+1)%2=1 by omega,show (2*n+1)/2=n by omega];rfl

theorem visitDate (P : Nat) (w : Bool) (n : Nat) : marks P (visit w n)=date P w n := by
  cases n with
  | zero => rfl
  | succ n => cases w with
    | false => exact late P n
    | true => exact early P n

theorem spacing (P i : Nat) : marks P i+2≤marks P (i+1) := by
  cases i with
  | zero => exact across P 0
  | succ i =>
    by_cases e : i%2=0
    · rw [show i=2*(i/2) by omega,early,late]
      have z := diverge P (i/2);omega
    rw [show i=2*(i/2)+1 by omega,late,show 2*(i/2)+2+1=2*(i/2+1)+1 by omega,early]
    exact across P (i/2+1)

theorem order {P m n : Nat} (l : m<n) : marks P m+2≤marks P n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have z := spacing P n
    by_cases e : m=n
    · exact e.symm ▸ z
    have t := ih (by omega)
    omega

theorem lower (P n : Nat) : n≤marks P n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => have := spacing P n;omega

def chosen (P i : Nat) := (List.range (i+1)).any (fun n => marks P n==i)

theorem visits (P i : Nat) : chosen P i=true ↔ ∃n,marks P n=i := by
  simp only [chosen,List.any_eq_true,List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨n,_,h⟩;exact ⟨n,h⟩
  rintro ⟨n,h⟩
  have l := lower P n
  exact ⟨n,by omega,h⟩

theorem arrive (P n : Nat) : chosen P (marks P n)=true :=
  (visits P _).2 ⟨n,rfl⟩

theorem gap {P n i : Nat} (l : marks P n<i) (h : i<marks P (n+1)) :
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
      have z := spacing P n
      rw [gap (n:=n) (i:=marks P n+1) (by omega) (by omega),Bool.and_false]
    rw [Bool.eq_false_iff.mpr e,Bool.false_and]

def capped (P N : Nat) : Delay.Schedule where
  live := fun i => chosen P i && decide (i≤N)
  first := by simp [show chosen P 0=true from arrive P 0]
  spaced := by
    intro i
    have h := (schedule P).spaced i
    change (chosen P i && chosen P (i+1))=false at h
    cases e : chosen P i <;> cases k : chosen P (i+1) <;> simp_all

def Through (p : Delay.Schedule) (P i : Nat) := ∀t,t≤i → p.live t=chosen P t

theorem Through.prefix {p : Delay.Schedule} {P i j : Nat} (a : Through p P i) (h : j≤i) :
    Through p P j := fun t l => a t (Nat.le_trans l h)

theorem cap_agrees (P N : Nat) : Through (capped P N) P N := by
  intro i small
  simp [capped,small]

theorem cap_cycle (P N i : Nat) (large : N+1≤i) :
    program (capped P N) (i+1)=program (capped P N) i := by
  simp [program,capped,show ¬i+1≤N by omega,show ¬i≤N by omega,show ¬i+1+1≤N by omega]

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Fork
