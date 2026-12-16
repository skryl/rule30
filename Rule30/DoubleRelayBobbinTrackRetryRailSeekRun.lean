import Rule30.DoubleRelayBobbinTrackRetryRailSeekReader

/-! First disagreement finds exactly the target on either channel.
These proof indices describe the block reached by the reader. They
are absent from the algorithm. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Rail.Seek
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Double (simple)
set_option Elab.async false

variable (p : CTS.Program)
local notation "D" => Queue.Diagonal.date p

def beginAt : Nat → Nat
  | 0 => 0
  | n+1 => D (3*n+2)+1

theorem bounds (n : Nat) :
    beginAt p n≤D (3*n+1) ∧ D (3*n+1)<D (3*n+2) ∧ beginAt p (n+1)=D (3*n+2)+1 := by
  refine ⟨?_,Queue.Diagonal.rising p (by omega),rfl⟩
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => exact Queue.Diagonal.rising p (by omega : 3*n+2<3*(n+1)+1)

theorem cover (k : Nat) : ∃n,beginAt p n≤k ∧ k≤D (3*n+2) := by
  induction k with
  | zero => exact ⟨0,Nat.le_refl _,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨n,l,r⟩ := ih
    by_cases h : k+1≤D (3*n+2)
    · exact ⟨n,by omega,h⟩
    obtain ⟨x,y,_⟩ := bounds p (n+1)
    exact ⟨n+1,by rw [beginAt];omega,by rw [beginAt] at x;omega⟩

variable (w : Word)
local notation "X" => Encoding.row (Queue.code p) w
local notation "F" => record p X
local notation "A" => Double.reg p simple F
local notation "T" => Sparse.Single.record p 0 w
local notation "M" => Double.measure p simple F
local notation "R" => memory p F

theorem drift {a k : Nat} {u : Memory} (e : R a=u) (l : a≤k) (r : k≤D u.rank) :
    R k=u := by
  induction k with
  | zero => rwa [show a=0 by omega] at e
  | succ k ih =>
    by_cases h : a=k+1
    · rwa [h] at e
    rw [memory,ih (by omega) (by omega),step,seen,searching p w (by omega : k<D u.rank)]
    rfl

theorem head_rank (n : Nat) : (Memory.mk (T n) none).rank=3*n+1 := by
  change 3*Sparse.Single.address (T n)+1=_
  rw [(unpack p w n).1]

theorem late_rank (n : Nat) (v : Bool) : (Memory.mk (T n) (some v)).rank=3*n+2 := by
  change 3*Sparse.Single.address (T n)+2=_
  rw [(unpack p w n).1]

theorem first_hit (n : Nat) :
    step p F (D (3*n+1)) ⟨T n,none⟩=(none,⟨T n,some (M n (A n)).1⟩) := by
  rw [step,seen,head_rank,found,time]
  rfl

theorem last_hit (n : Nat) :
    step p F (D (3*n+2)) ⟨T n,some (M n (A n)).1⟩=
      (some (tape p w n).head?,⟨T (n+1),none⟩) := by
  rw [step,seen,late_rank,found,time]
  change (some (finish p (T n) (M n (A n))).1,Memory.mk (finish p (T n) (M n (A n))).2 none)=_
  rw [decode]

theorem stage (n : Nat) :
    R (beginAt p n)=⟨T n,none⟩ ∧
    R (D (3*n+1))=⟨T n,none⟩ ∧
    R (D (3*n+2))=⟨T n,some (M n (A n)).1⟩ := by
  have advance (m : Nat) (e : R (beginAt p m)=⟨T m,none⟩) :
      R (D (3*m+1))=⟨T m,none⟩ ∧
      R (D (3*m+2))=⟨T m,some (M m (A m)).1⟩ := by
    obtain ⟨l,r,_⟩ := bounds p m
    have a := drift p w e l (by rw [head_rank];exact Nat.le_refl _)
    refine ⟨a,drift p w (a:=D (3*m+1)+1) ?_ r (by rw [late_rank];exact Nat.le_refl _)⟩
    rw [memory,a,first_hit]
  have e : R (beginAt p n)=⟨T n,none⟩ := by
    induction n with
    | zero =>
      simp [beginAt,memory,Sparse.Single.record,Sparse.reg,Sparse.zero,
        Sparse.Single.save,Sparse.Single.credit]
    | succ n ih => rw [beginAt,memory,(advance n ih).2,last_hit]
  exact ⟨e,advance n e⟩

theorem online (n : Nat) :
    result p F (D (3*n+2))=some (tape p w n).head? := by
  rw [result,(stage p w n).2.2,last_hit]

theorem quiet {n k : Nat} (l : beginAt p n≤k) (r : k<D (3*n+2)) :
    result p F k=none := by
  obtain ⟨u,a,_⟩ := stage p w n
  rcases Nat.lt_trichotomy k (D (3*n+1)) with h|h|h
  · rw [result,drift p w u l (by rw [head_rank];omega),step,seen,head_rank,
      searching p w h];rfl
  · rw [h,result,a,first_hit]
  have v : R (D (3*n+1)+1)=⟨T n,some (M n (A n)).1⟩ := by rw [memory,a,first_hit]
  rw [result,drift p w v h (by rw [late_rank];omega),step,seen,late_rank,
    searching p w r]
  rfl

theorem emitted (k : Nat) (h : Option Bool) :
    result p F k=some h ↔ ∃n,k=D (3*n+2) ∧ h=(tape p w n).head? := by
  constructor
  · intro y
    obtain ⟨n,l,r⟩ := cover p k
    rcases Nat.eq_or_lt_of_le r with b|b
    · rw [b,online] at y
      exact ⟨n,b,(Option.some.inj y).symm⟩
    rw [quiet p w l b] at y
    contradiction
  rintro ⟨n,rfl,rfl⟩
  exact online p w n

end Rule30.DoubleRelay.Bobbin.Track.Retry.Rail.Seek
