import Rule30.DrumPitchLogicIntakeForkDates

/-! The finite controller follows the union of the two date lists.
Its physical input at the nth noninitial date of branch w is exactly
the test a = w. At high inputs the rear phase alternates. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Fork
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def stage : Nat → Mode
  | 0 => 0
  | i+1 => turn (stage i)

def firstMode (t : Bool) : Mode := if t then 1 else 3
def secondMode (t : Bool) : Mode := if t then 2 else 4

theorem complement (n : Nat) : phaseAt true n=(!phaseAt false n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [phaseAt,phaseAt,ih]

theorem firstStage (n : Nat) : stage (2*n+1)=firstMode (phaseAt false (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)+1=2*n+1+1+1 by omega,stage,stage,ih,phaseAt]
    exact (by decide : ∀t,turn (turn (firstMode t))=firstMode (!t)) _

theorem secondStage (n : Nat) : stage (2*n+2)=secondMode (phaseAt false (n+1)) := by
  rw [stage,firstStage]
  exact (by decide : ∀t,turn (firstMode t)=secondMode t) _

theorem signals (w a : Bool) (n : Nat) :
    front (pair (stage (visit w (n+1))) a)=(a==w) ∧
    rear (pair (stage (visit w (n+1))) w)=phaseAt w (n+1) := by
  cases w with
  | true =>
    rw [visit,if_pos rfl,firstStage,complement]
    exact (by decide : ∀t a,front (pair (firstMode t) a)=(a==true) ∧
      rear (pair (firstMode t) true)=(!t)) _ _
  | false =>
    rw [visit,if_neg (by decide),secondStage]
    exact (by decide : ∀t a,front (pair (secondMode t) a)=(a==false) ∧
      rear (pair (secondMode t) false)=t) _ _

theorem fires (w : Bool) (n : Nat) :
    active (stage (visit w n)) w=true ∧ rear (pair (stage (visit w n)) w)=phaseAt w n := by
  cases n with
  | zero => cases w <;> exact ⟨rfl,rfl⟩
  | succ n => exact ⟨(signals w w n).1.trans (by simp),(signals w w n).2⟩

variable {p : Delay.Schedule} {P i n : Nat}

private theorem hold {l r : Nat} (h : l≤r) (dark : ∀k,l≤k → k<r → p.live k=false) :
    mode p r=mode p l := by
  induction r with
  | zero => rw [show l=0 by omega]
  | succ r ih =>
    by_cases e : l=r+1
    · rw [e]
    rw [mode,dark r (by omega) (by omega),if_neg (by decide)]
    exact ih (by omega) (fun k v w => dark k v (by omega))

theorem clock (h : Through p P (marks P n)) : mode p (marks P n)=stage n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have l := spacing P n
    have z : p.live (marks P n)=true := (h _ (by omega)).trans (arrive P n)
    have dark (k : Nat) (lo : marks P n+1≤k) (hi : k<marks P (n+1)) : p.live k=false :=
      (h k (by omega)).trans (gap (by omega) hi)
    rw [hold (by omega) dark,mode,z,if_pos rfl,ih (h.prefix (by omega)),stage]

theorem clockAt (w : Bool) (h : Through p P (date P w n)) :
    p.live (date P w n)=true ∧ mode p (date P w n)=stage (visit w n) := by
  rw [←visitDate] at h ⊢
  exact ⟨(h _ (Nat.le_refl _)).trans (arrive P _),clock h⟩

theorem value (w a : Bool) (h : Through p P (date P w n)) :
    visible p (date P w n) a=pair (stage (visit w n)) a := by
  obtain ⟨l,r⟩ := clockAt w h
  rw [visible,register,l,r,(by decide : ∀u,Delay.visible true u=u)]

theorem high (a : Bool) (h : Through p P i) :
    front (visible p i a)=true ↔ ∃n,date P a n=i := by
  constructor
  · intro e
    have b := e
    rw [visible,(Delay.values _ _).2.2.1,Bool.and_eq_true,h i (Nat.le_refl _)] at b
    obtain ⟨n,rfl⟩ := (visits P _).1 b.1
    cases n with
    | zero => exact ⟨0,rfl⟩
    | succ n =>
      by_cases z : n%2=0
      · have t : marks P (n+1)=date P true (n/2+1) := by rw [marks,z];rfl
        rw [t] at h e
        rw [value true a h,(signals _ _ _).1,beq_iff_eq] at e
        rw [e,t]
        exact ⟨_,rfl⟩
      have t : marks P (n+1)=date P false (n/2+1) := by
        rw [marks,beq_eq_false_iff_ne.mpr z]
      rw [t] at h e
      rw [value false a h,(signals _ _ _).1,beq_iff_eq] at e
      rw [e,t]
      exact ⟨_,rfl⟩
  rintro ⟨n,rfl⟩
  rw [value a a h]
  exact (fires a n).1

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Fork
