import Rule30.DoublePortMaskState
import Rule30.DoubleScheduleTag
import Rule30.DoubleScheduleSearch

/-!
Signed scheduling and recovery for arbitrary 16-entry C tables.
Each complete period loses exactly 30 units of B and 16 of C. This
gives a jump to any date and two bounded searches for each counter.
-/
namespace Rule30.Double.Mask

private def block (s : State) (q : Int) : State :=
  ⟨s.a,s.b-30*q,s.c-16*q⟩

private theorem block_step (m : Table) (s : State) (q : Int) :
    step m (block s q)=block (step m s) q := by
  have e : (s.b-30*q)%2=s.b%2 := by omega
  simp only [block,step,State.next,State.p,e]
  congr 1 <;> omega

private theorem iterate_step (m : Table) (s : State) (n : Nat) :
    step m (iterateSource (step m) s n)=iterateSource (step m) s (n+1) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih (step m s)

/-- Jump over complete periods, then perform at most 31 individual steps.
The Euclidean remainder applies to negative times as well. -/
def atTime (m : Table) (s : State) (t : Int) : State :=
  block (iterateSource (step m) s (t%32).toNat) (t/32)

theorem atTime_block (m : Table) (s : State) (q : Int) :
    atTime m s (32*q)=⟨s.a,s.b-30*q,s.c-16*q⟩ := by
  rw [atTime,show (32*q%32).toNat=0 by omega,show 32*q/32=q by omega]
  rfl

@[simp] theorem atTime_zero (m : Table) (s : State) : atTime m s 0=s := by
  simpa using atTime_block m s 0

theorem atTime_succ (m : Table) (s : State) (t : Int) :
    atTime m s (t+1)=step m (atTime m s t) := by
  rw [atTime,atTime,block_step,iterate_step]
  by_cases h : t%32=31
  · rw [show ((t+1)%32).toNat=0 by omega,show (t%32).toNat+1=32 by omega,
        step32,iterateSource]
    simp only [block]
    congr 1 <;> omega
  · rw [show ((t+1)%32).toNat=(t%32).toNat+1 by omega,
      show (t+1)/32=t/32 by omega]

theorem atTime_pred (m : Table) (s : State) (t : Int) :
    atTime m s (t-1)=prev m (atTime m s t) := by
  have h := atTime_succ m s (t-1)
  rw [Int.sub_add_cancel] at h
  rw [h,prev_step]

theorem atTime_add (m : Table) (s : State) (i j : Int) :
    atTime m (atTime m s i) j=atTime m s (i+j) := by
  obtain ⟨n,rfl|rfl⟩ : ∃ n : Nat, j=↑n ∨ j= -↑n := ⟨_,Int.natAbs_eq j⟩
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [show i+↑(n+1:Nat)=i+n+1 by omega,
          show (↑(n+1:Nat):Int)=n+1 by omega,atTime_succ,atTime_succ,ih]
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [show i+ -↑(n+1:Nat)=i+ -↑n-1 by omega,
          show (-↑(n+1:Nat):Int)= -↑n-1 by omega,atTime_pred,atTime_pred,ih]

@[simp] theorem atTime_one (m : Table) (s : State) : atTime m s 1=step m s := by
  simpa using atTime_succ m s 0

theorem step_atTime (m : Table) (s : State) (t : Int) :
    atTime m (step m s) t=atTime m s (t+1) := by
  rw [← atTime_one m s,atTime_add,Int.add_comm]

theorem prev_atTime (m : Table) (s : State) (t : Int) :
    atTime m (prev m s) t=atTime m s (t-1) := by
  simpa using (step_atTime m (prev m s) (t-1)).symm

theorem atTime_nat (m : Table) (s : State) (n : Nat) :
    atTime m s ↑n=iterateSource (step m) s n := by
  induction n with
  | zero => simp [iterateSource]
  | succ n ih =>
    rw [show (↑(n+1:Nat):Int)=n+1 by omega,atTime_succ,ih,iterate_step]

def firstB (m : Table) (s : State) := Schedule.start (fun t => (atTime m s t).b) 30
def lastB  (m : Table) (s : State) := Schedule.finish (fun t => (atTime m s t).b) 30
def firstC (m : Table) (s : State) := Schedule.start (fun t => (atTime m s t).c) 16
def lastC  (m : Table) (s : State) := Schedule.finish (fun t => (atTime m s t).c) 16

theorem b_interval (m : Table) (s : State) :
    firstB m s ≤ lastB m s ∧
      ∀ i, (atTime m s i).b=0 ↔ firstB m s ≤ i ∧ i ≤ lastB m s := by
  apply Schedule.interval (fun t => (atTime m s t).b) 30 (by decide)
  · intro i
    rw [atTime_succ]
    exact (step_bounds m (atTime m s i)).1
  · intro q
    rw [atTime_block,atTime_zero]

theorem c_interval (m : Table) (s : State) :
    firstC m s ≤ lastC m s ∧
      ∀ i, (atTime m s i).c=0 ↔ firstC m s ≤ i ∧ i ≤ lastC m s := by
  apply Schedule.interval (fun t => (atTime m s t).c) 16 (by decide)
  · intro i
    rw [atTime_succ]
    exact (step_bounds m (atTime m s i)).2
  · intro q
    rw [atTime_block,atTime_zero]

theorem exists_b_zero (m : Table) (s : State) : ∃ t, (atTime m s t).b=0 :=
  ⟨firstB m s,((b_interval m s).2 _).mpr ⟨Int.le_refl _,(b_interval m s).1⟩⟩

theorem exists_c_zero (m : Table) (s : State) : ∃ t, (atTime m s t).c=0 :=
  ⟨firstC m s,((c_interval m s).2 _).mpr ⟨Int.le_refl _,(c_interval m s).1⟩⟩

def first (m : Table) (s : State) := min (firstB m s) (firstC m s)
def last (m : Table) (s : State) := max (lastB m s) (lastC m s)

private theorem active (m : Table) (s : State) (t : Int) :
    (atTime m s t).tag ≠ 0 ↔
      (firstB m s ≤ t ∧ t ≤ lastB m s) ∨ (firstC m s ≤ t ∧ t ≤ lastC m s) := by
  rw [← (b_interval m s).2,← (c_interval m s).2,ne_eq,State.tag_eq_zero]
  omega

theorem first_le_last (m : Table) (s : State) : first m s ≤ last m s := by
  unfold first last
  have := (b_interval m s).1
  omega

theorem first_active (m : Table) (s : State) : (atTime m s (first m s)).tag ≠ 0 := by
  rw [active,first]
  have := (b_interval m s).1
  have := (c_interval m s).1
  omega

theorem last_active (m : Table) (s : State) : (atTime m s (last m s)).tag ≠ 0 := by
  rw [active,last]
  have := (b_interval m s).1
  have := (c_interval m s).1
  omega

theorem bounds {m : Table} {s : State} {t : Int} (h : (atTime m s t).tag ≠ 0) :
    first m s ≤ t ∧ t ≤ last m s := by
  rw [active] at h
  unfold first last
  omega

theorem first_atTime (m : Table) (s : State) (t : Int) :
    first m (atTime m s t)=first m s-t := by
  have h := first_active m (atTime m s t)
  rw [atTime_add] at h
  have l := (bounds h).1
  have r := (bounds (m:=m) (s:=atTime m s t) (t:=first m s-t)
    (by rw [atTime_add,show t+(first m s-t)=first m s by omega]; exact first_active m s)).1
  omega

theorem last_atTime (m : Table) (s : State) (t : Int) :
    last m (atTime m s t)=last m s-t := by
  have h := last_active m (atTime m s t)
  rw [atTime_add] at h
  have r := (bounds h).2
  have l := (bounds (m:=m) (s:=atTime m s t) (t:=last m s-t)
    (by rw [atTime_add,show t+(last m s-t)=last m s by omega]; exact last_active m s)).2
  omega

theorem first_step (m : Table) (s : State) : first m (step m s)=first m s-1 := by
  simpa using first_atTime m s 1

theorem last_step (m : Table) (s : State) : last m (step m s)=last m s-1 := by
  simpa using last_atTime m s 1

theorem atTime_shift (m : Table) (s : State) (i j t : Int) :
    atTime m (s.shift i j) t=(atTime m s t).shift i j := by
  rw [atTime,atTime,shift_run]
  simp only [block,State.shift]
  congr 1 <;> omega

private theorem differences (m : Table) {s r : State} (ha : s.a=r.a) (n : Nat) :
    (iterateSource (step m) s n).b - (iterateSource (step m) r n).b = s.b-r.b ∧
    (s.b=r.b →
      (iterateSource (step m) s n).c - (iterateSource (step m) r n).c = s.c-r.c) := by
  induction n generalizing s r with
  | zero => exact ⟨rfl,fun _ => rfl⟩
  | succ n ih =>
    rw [iterateSource,iterateSource]
    obtain ⟨b,c⟩ := ih (s:=step m s) (r:=step m r) (by simp only [step,State.next,ha])
    constructor
    · rw [b]
      simp only [step,State.next,ha]
      omega
    intro h
    rw [c (by simp only [step,State.next,ha,h])]
    simp only [step,State.p,ha,h]
    omega

theorem atTime_diff (m : Table) {s r : State} (ha : s.a=r.a) (t : Int) :
    (atTime m s t).b - (atTime m r t).b = s.b-r.b ∧
    (s.b=r.b → (atTime m s t).c - (atTime m r t).c = s.c-r.c) := by
  obtain ⟨b,c⟩ := differences m ha (t%32).toNat
  simp only [atTime,block]
  constructor
  · omega
  · intro e
    have := c e
    omega

/-- Equal phases keep the B difference constant. Once B is known,
the same argument recovers C. Just one common zero of each type suffices. -/
theorem eq_of_common_zeros {m : Table} {s r : State} (ha : s.a=r.a)
    (hb : ∃ t, (atTime m s t).b=0 ∧ (atTime m r t).b=0)
    (hc : ∃ t, (atTime m s t).c=0 ∧ (atTime m r t).c=0) : s=r := by
  obtain ⟨i,h₁,h₂⟩ := hb
  obtain ⟨j,h₃,h₄⟩ := hc
  have b : s.b=r.b := by
    have := (atTime_diff m ha i).1
    omega
  have c : s.c=r.c := by
    have := (atTime_diff m ha j).2 b
    omega
  change State.mk s.a s.b s.c = State.mk r.a r.b r.c
  rw [ha,b,c]

theorem eq_of_a_tag {m : Table} {s r : State} (ha : s.a=r.a)
    (ht : ∀ t, (atTime m s t).tag=(atTime m r t).tag) : s=r := by
  obtain ⟨i,b⟩ := exists_b_zero m s
  obtain ⟨j,c⟩ := exists_c_zero m s
  refine eq_of_common_zeros (m:=m) ha ⟨i,b,?_⟩ ⟨j,c,?_⟩
  · rw [← State.tag_b,← ht,State.tag_b]
    exact b
  · rw [← State.tag_c,← ht,State.tag_c]
    exact c

/-- B's loss depends only on the phase. With B restored, the loss
of C can also be measured starting at zero. -/
def restore (m : Table) (a : Fin 16) (i j : Int) : State :=
  let b := -(atTime m ⟨a,0,0⟩ i).b
  let c := -(atTime m ⟨a,b,0⟩ j).c
  ⟨a,b,c⟩

@[simp] theorem restore_a (m : Table) (a : Fin 16) (i j : Int) :
    (restore m a i j).a=a := rfl

theorem restore_dates (m : Table) (a : Fin 16) (i j : Int) :
    (atTime m (restore m a i j) i).b=0 ∧ (atTime m (restore m a i j) j).c=0 := by
  let b := -(atTime m ⟨a,0,0⟩ i).b
  have u := (atTime_diff m (s:=restore m a i j) (r:=⟨a,0,0⟩) rfl i).1
  have v := (atTime_diff m (s:=restore m a i j) (r:=⟨a,b,0⟩) rfl j).2 rfl
  change (atTime m (restore m a i j) i).b - _ = -(atTime m ⟨a,0,0⟩ i).b - 0 at u
  change (atTime m (restore m a i j) j).c - _ = -(atTime m ⟨a,b,0⟩ j).c - 0 at v
  omega

theorem restore_eq (m : Table) (s : State) (i j : Int)
    (hb : (atTime m s i).b=0) (hc : (atTime m s j).c=0) :
    restore m s.a i j=s := by
  obtain ⟨u,v⟩ := restore_dates m s.a i j
  exact eq_of_common_zeros (m:=m) rfl ⟨i,u,hb⟩ ⟨j,v,hc⟩

theorem joint_interval (m : Table) (s : State) (i : Int) :
    (atTime m s i).tag=3 ↔
      max (firstB m s) (firstC m s) ≤ i ∧ i ≤ min (lastB m s) (lastC m s) := by
  rw [State.tag_three,(b_interval m s).2,(c_interval m s).2]
  omega

/-- Check for a simultaneous zero at or after a given date. -/
def jointAtOrAfter (m : Table) (s : State) (d : Int) : Bool :=
  decide (max d (max (firstB m s) (firstC m s)) ≤ min (lastB m s) (lastC m s))

theorem jointAtOrAfter_iff (m : Table) (s : State) (d : Int) :
    jointAtOrAfter m s d=true ↔ ∃ t ≥ d, (atTime m s t).tag=3 := by
  rw [jointAtOrAfter,decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨max d (max (firstB m s) (firstC m s)),by omega,?_⟩
    rw [joint_interval]
    omega
  · rintro ⟨t,l,h⟩
    rw [joint_interval] at h
    omega

theorem joint_future (m : Table) (s : State) :
    jointAtOrAfter m s 0=true ↔ ∃ n : Nat, (iterateSource (step m) s n).tag=3 := by
  rw [jointAtOrAfter_iff]
  constructor
  · rintro ⟨t,h,z⟩
    exact ⟨t.toNat,by rw [← atTime_nat,show (↑t.toNat:Int)=t by omega]; exact z⟩
  · rintro ⟨n,h⟩
    exact ⟨n,by omega,by rwa [atTime_nat]⟩

end Rule30.Double.Mask
