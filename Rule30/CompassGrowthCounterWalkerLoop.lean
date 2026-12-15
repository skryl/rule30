import Rule30.CompassGrowthCounterWalker

/-!
Every excursion covers exactly the interval to the next observation.
In particular the finite direction bit suppresses reports both at
the initial origin and on every tick between visits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Clock.Walker

variable {s : Nat → Crop}

theorem interval (a : Clear s) (i : Nat) :
    ∃ t, t≤i+1 ∧ remaining s 1 t=0 ∧ i+1<t+1+jump (align (s t)) ∧
      track s (i+1)=position (1+jump (align (s t))) (i+1-t) := by
  induction i with
  | zero => exact ⟨1,Nat.le_refl _,(start_at s 1).1,by omega,(start _).symm⟩
  | succ i ih =>
    obtain ⟨t,l,q,b,e⟩ := ih
    let n := 1+jump (align (s t))
    let j := i+1-t
    have m := motion a q j (by unfold j;omega)
    rw [show t+j=i+1 by unfold j;omega] at m
    have f : track s (i+1+1)=position n (j+1) := by
      rw [track,e]
      exact m
    by_cases g : i+1+1<t+1+jump (align (s t))
    · refine ⟨t,by omega,q,g,?_⟩
      rw [show i+1+1-t=j+1 by unfold j;omega]
      exact f
    have d : i+1+1=t+1+jump (align (s t)) := by omega
    have y : remaining s 1 (i+1+1)=0 := by rw [d];exact (next_at q).1
    refine ⟨i+1+1,Nat.le_refl _,y,by omega,?_⟩
    rw [Nat.sub_self,start,f,show j+1=n by unfold j n;omega,finish]

theorem returns (a : Clear s) (t : Nat) :
    track s t=.back 0 ↔ remaining s 1 t=0 := by
  cases t with
  | zero => simp [track,remaining]
  | succ i =>
    obtain ⟨j,l,q,d,e⟩ := interval a i
    rw [e,active (by omega)]
    by_cases b : j=i+1
    · subst j
      simp [q]
    have f := (next_at q).2 (i+1) (by omega) d
    omega

theorem coincide (a : Clear s) (t : Nat) : fire (s t) (track s t)=Clock.fire s 1 t := by
  rw [fire,Clock.fire,decide_eq_decide.mpr (returns a t)]

variable {k : Nat} (p : Program k) (c : State k)

theorem exact (a : Stream s (code.row (input p c))) (t : Nat) :
    fire (s t) (track s t)=true ↔
      ∃ n, t=tickAt (input p c) n ∧ Two.stopped p (source p c n) := by
  rw [coincide (clear p c a)]
  exact Clock.exact p c a t

theorem equivalent (a : Stream s (code.row (input p c))) :
    Halts (Two.step p) (Two.stopped p) c ↔ ∃ t, fire (s t) (track s t)=true := by
  rw [Clock.equivalent p c a]
  simp only [coincide (clear p c a)]

theorem report_at (a : Stream s (code.row (input p c))) (n : Nat) :
    let t := tickAt (input p c) n
    let z := align (s t)
    let d := source p c n
    track s t=.back 0 ∧ report z=⟨k,p,d⟩ ∧ bit z=expected p d ∧
      (fire (s t) (track s t)=true ↔ Two.stopped p d) := by
  dsimp only
  rw [returns (clear p c a),coincide (clear p c a)]
  exact Clock.record p c a n

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Clock.Walker
