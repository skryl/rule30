import Rule30.DoubleRelayBobbinTrackLatchEdgeBudgetState

/-! An all-tick finite listener. One hit arms the next four received
intervals. The second hit in that window latches permanently. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Sparse
open Budget (heard Match)
set_option Elab.async false

def count (g : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t+1 => count g t+(g t).toNat

def Hit (lit : Bool) (g : Nat → Bool) (t : Nat) := ∃a,Match lit (heard g) a t

def Ticket (lit : Bool) (g : Nat → Bool) (n j : Nat) :=
  ∃b,b<n ∧ Hit lit g b ∧ count g n+j≤count g b+4

def Near (lit : Bool) (g : Nat → Bool) (n : Nat) :=
  ∃c,c<n ∧ Ticket lit g c 0 ∧ Hit lit g c

structure State where
  age : Fin 8
  arm : Fin 6
  deriving DecidableEq

def index (s : State) : Fin 48 := ⟨8*s.arm.val+s.age.val,by omega⟩

theorem unique {s t : State} (h : index s=index t) : s=t := by
  have e := congrArg Fin.val h
  cases s;cases t
  simp only [index] at e
  congr 1 <;> apply Fin.ext <;> omega

def update (r : Fin 6) (pulse hit : Bool) : Fin 6 :=
  if r.val=5 then 5 else if hit then (if r.val=0 then 4 else 5)
  else ⟨r.val-pulse.toNat,by omega⟩

def next (lit : Bool) (s : State) (pulse : Bool) : State :=
  let prior : Budget.State 0 := ⟨s.age,⟨0,by decide⟩⟩
  ⟨(Budget.next lit prior pulse).age,update s.arm pulse (Budget.valid lit prior pulse)⟩

def state (lit : Bool) (g : Nat → Bool) : Nat → State
  | 0 => ⟨7,0⟩
  | i+1 => next lit (state lit g i) (g i)

def arm (lit : Bool) (g : Nat → Bool) (n : Nat) := (state lit g n).arm.val

def alarm (lit : Bool) (g : Nat → Bool) (n : Nat) := decide (arm lit g n=5)

variable {g : Nat → Bool} {lit : Bool} {n j : Nat}

theorem timer (lit : Bool) (g : Nat → Bool) (n : Nat) :
    (state lit g n).age=(Budget.state lit 0 g n).age := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [state,next,Budget.state,Budget.next,ih]

theorem step (lit : Bool) (g : Nat → Bool) (n : Nat) :
    arm lit g (n+1)=(update (state lit g n).arm (g n)
      (Budget.valid lit (Budget.state lit 0 g n) (g n))).val := by
  simp only [arm,state,next,Budget.valid,timer]

theorem step_value (lit : Bool) (g : Nat → Bool) (n : Nat) :
    arm lit g (n+1)=if arm lit g n=5 then 5 else
      if Budget.valid lit (Budget.state lit 0 g n) (g n) then
        (if arm lit g n=0 then 4 else 5) else arm lit g n-(g n).toNat := by
  rw [step,update]
  unfold arm
  split
  · rfl
  split
  · split <;> rfl
  rfl

theorem near_succ (lit : Bool) (g : Nat → Bool) (n : Nat) :
    Near lit g (n+1) ↔ Near lit g n ∨ (Ticket lit g n 0 ∧ Hit lit g n) := by
  constructor
  · rintro ⟨b,l,y,z⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with r|rfl
    · exact .inl ⟨_,r,y,z⟩
    exact .inr ⟨y,z⟩
  rintro (⟨b,l,y,z⟩|⟨y,z⟩)
  · exact ⟨b,by omega,y,z⟩
  exact ⟨n,by omega,y,z⟩

theorem ticket_succ (lit : Bool) (g : Nat → Bool) (n j : Nat) :
    Ticket lit g (n+1) j ↔ Ticket lit g n (j+(g n).toNat) ∨ (Hit lit g n ∧ j<4) := by
  constructor
  · rintro ⟨b,l,y,z⟩
    rw [count] at z
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with r|rfl
    · exact .inl ⟨_,r,y,by omega⟩
    obtain ⟨a,gap⟩ := y
    have p : g b=true := gap.1.2.2.1
    rw [p] at z
    exact .inr ⟨⟨a,gap⟩,by simp only [Bool.toNat_true] at z;omega⟩
  rintro (⟨b,l,y,z⟩|⟨⟨a,gap⟩,y⟩)
  · exact ⟨b,by omega,y,by rw [count];omega⟩
  have p : g n=true := gap.1.2.2.1
  exact ⟨n,by omega,⟨a,gap⟩,by rw [count,p,Bool.toNat_true];omega⟩

private theorem invariant (lit : Bool) (g : Nat → Bool) (n : Nat) :
    (arm lit g n=5 ↔ Near lit g n) ∧
      (arm lit g n≠5 → ∀j,j<arm lit g n ↔ Ticket lit g n j) := by
  induction n with
  | zero => simp [arm,state,Ticket,Near]
  | succ n ih =>
    have ht : Budget.valid lit (Budget.state lit 0 g n) (g n)=true ↔ Hit lit g n :=
      Budget.exact lit 0 g n
    have b : arm lit g n<6 := (state lit g n).arm.isLt
    rw [near_succ,←ih.1,step_value]
    by_cases e : arm lit g n=5
    · simp [e]
    have j := ih.2 e
    rw [←j 0,←ht,if_neg e]
    by_cases ok : Budget.valid lit (Budget.state lit 0 g n) (g n)=true
    · rw [if_pos ok]
      by_cases z : arm lit g n=0
      · rw [if_pos z]
        refine ⟨by omega,fun _ i => ?_⟩
        rw [ticket_succ,←j,←ht]
        simp [ok,z]
      rw [if_neg z]
      exact ⟨by simp [ok,e];omega,fun w => False.elim (w rfl)⟩
    rw [if_neg ok]
    refine ⟨by simp [ok,e];omega,fun _ i => ?_⟩
    rw [ticket_succ,←j,←ht]
    simp [ok]
    omega

theorem exact (lit : Bool) (g : Nat → Bool) (n : Nat) :
    alarm lit g n=true ↔ Near lit g n := by
  rw [alarm,decide_eq_true_eq,(invariant lit g n).1]

theorem stable (r : alarm lit g j=true) (l : j≤n) : alarm lit g n=true := by
  obtain ⟨c,h,p,q⟩ := (exact _ _ _).mp r
  exact (exact _ _ _).mpr ⟨c,by omega,p,q⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Sparse
