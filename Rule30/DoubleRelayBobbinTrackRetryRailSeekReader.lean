import Rule30.DoubleRelayBobbinTrackRetryRailSeekWord

/-! One block at a time. No decision ray position or hypothetical
reference trajectory occurs in these definitions. The pending trit
either requests the first reading or stores its value. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Rail.Seek
open Rotor.Front.Pair.Compass
open Queue.Diagonal (Column)
set_option Elab.async false

structure Memory where
  value : Nat
  pending : Option Bool
  deriving DecidableEq, Repr

def Memory.channel (u : Memory) : Channel := if u.pending.isSome then .late else .head
def Memory.rank (u : Memory) := index (3*Sparse.Single.address u.value) u.channel

/-- The outer option distinguishes a command report from a silent block. -/
abbrev Output := Option (Option Bool)

variable (p : CTS.Program)

def appointments (k : Nat) (u : Memory) : Option (Nat × Nat) :=
  if u.rank<k then
    let e := phase p u.value u.channel
    some (first p k u.rank e,second p k u.rank e)
  else none

def seen (C : Column) (k : Nat) (u : Memory) :=
  probe p C k u.rank (phase p u.value u.channel)

def take (u : Memory) (b : Option Bool) : Output × Memory :=
  match b with
  | none => (none,u)
  | some v =>
    match u.pending with
    | none => (none,⟨u.value,some v⟩)
    | some x =>
      let (h,t) := finish p u.value (x,v)
      (some h,⟨t,none⟩)

def step (C : Column) (k : Nat) (u : Memory) := take p u (seen p C k u)

def memory (C : Column) : Nat → Memory
  | 0 => ⟨0,none⟩
  | k+1 => (step p C k (memory C k)).2

def result (C : Column) (k : Nat) := (step p C k (memory p C k)).1

def report (C : Column) (t : Nat) :=
  ∃k,t=block p (k+1) ∧ result p C k=some none

theorem scheduled {k a b : Nat} {u : Memory} (h : appointments p k u=some (a,b)) :
    block p k≤a ∧ a<b ∧ b<block p (k+1) ∧ b=a+unit p u.rank := by
  unfold appointments at h
  split at h
  next l =>
    cases h
    obtain ⟨x,y,z⟩ := inside p l (phase p u.value u.channel)
    exact ⟨x,y,z,rfl⟩
  contradiction

theorem only_two (C : Column) (k : Nat) (u : Memory) :
    step p C k u=take p u (match appointments p k u with
      | none => none
      | some (a,b) => if C a=C b then none else some (C a)) := by
  simp only [step,seen,appointments,probe]
  split <;> rfl

theorem memory_before {C F : Column} {k : Nat}
    (h : ∀t,t<block p k → C t=F t) : memory p C k=memory p F k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have a := ih (fun t l => h t (Nat.lt_trans l (increasing p (Nat.lt_succ_self k))))
    have b := fun t (_ : block p k≤t) (l : t<block p (k+1)) => h t l
    rw [memory,memory,a,step,step,seen,seen,local_pair p b]

theorem causal {C F : Column} {k : Nat}
    (h : ∀t,t<block p (k+1) → C t=F t) :
    result p C k=result p F k ∧ memory p C (k+1)=memory p F (k+1) := by
  refine ⟨?_,memory_before p h⟩
  have a := memory_before p (k:=k)
    (fun t l => h t (Nat.lt_trans l (increasing p (Nat.lt_succ_self k))))
  have b := fun t (_ : block p k≤t) (l : t<block p (k+1)) => h t l
  rw [result,result,a,step,step,seen,seen,local_pair p b]

end Rule30.DoubleRelay.Bobbin.Track.Retry.Rail.Seek
