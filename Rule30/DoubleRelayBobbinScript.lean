import Rule30.DoubleRelayBobbinScriptRun

/-! The same eighteen control states can interpret every finite
two-counter program. The read-only script depends on the table alone. -/
namespace Rule30.DoubleRelay.Bobbin.Script
set_option Elab.async false

variable {m : Nat} (p : Table m) (s : State m)

theorem instruction (h : ¬ Two.stopped p s) :
    Travel (tape p) (initial p s) (initial p (Two.step p s)) := by
  obtain ⟨t,u⟩ := fetch p s
  apply u.trans
  unfold Two.stopped at h
  unfold Two.step
  cases e : p s.pc with
  | halt => contradiction
  | incX q =>
    refine Travel.trans ?_ (branch (tape p) (s.x+1) s.y q.val (field 0 t))
    exact ⟨3,by decide,rfl⟩
  | incY q =>
    refine Travel.trans ?_ (branch (tape p) s.x (s.y+1) q.val (field 0 t))
    exact ⟨4,by decide,rfl⟩
  | decX q z =>
    cases s.x with
    | zero =>
      refine Travel.trans ?_ (discard (tape p) 0 s.y q.val z.val t)
      exact ⟨5,by decide,rfl⟩
    | succ n =>
      refine Travel.trans ?_ (branch (tape p) n s.y q.val (field z.val t))
      exact ⟨5,by decide,rfl⟩
  | decY q z =>
    cases s.y with
    | zero =>
      refine Travel.trans ?_ (discard (tape p) s.x 0 q.val z.val t)
      exact ⟨6,by decide,rfl⟩
    | succ n =>
      refine Travel.trans ?_ (branch (tape p) s.x n q.val (field z.val t))
      exact ⟨6,by decide,rfl⟩

theorem terminal (h : Two.stopped p s) :
    Halts (step program (tape p)) (stopped program) (initial p s) := by
  obtain ⟨t,k,_,u⟩ := fetch p s
  unfold Two.stopped at h
  rw [h] at u
  exact ⟨k+1,by rw [append,u];rfl⟩

theorem stable {v : Config PC} (h : stopped program v) (n : Nat) :
    iterateSource (step program (tape p)) v n=v := by
  unfold stopped at h
  induction n with
  | zero => rfl
  | succ n ih => rwa [iterateSource,step,h]

theorem correct :
    Halts (step program (tape p)) (stopped program) (initial p s) ↔
    Halts (Two.step p) (Two.stopped p) s := by
  constructor
  · rintro ⟨n,e⟩
    induction n using Nat.strongRecOn generalizing s with
    | ind n ih =>
      by_cases h : Two.stopped p s
      · exact ⟨0,h⟩
      obtain ⟨k,l,a⟩ := instruction p s h
      have d : k≤n := by
        by_cases g : k≤n
        · exact g
        rw [show k=n+(k-n) by omega,append,stable p e] at a
        rw [a] at e
        contradiction
      rw [←Nat.add_sub_of_le d,append,a] at e
      obtain ⟨j,g⟩ := ih (n-k) (by omega) (Two.step p s) e
      exact ⟨j+1,g⟩
  rintro ⟨n,e⟩
  induction n generalizing s with
  | zero => exact terminal p s e
  | succ n ih =>
    by_cases h : Two.stopped p s
    · exact terminal p s h
    obtain ⟨k,_,a⟩ := instruction p s h
    obtain ⟨j,g⟩ := ih (Two.step p s) e
    exact ⟨k+j,by rw [append,a];exact g⟩

end Rule30.DoubleRelay.Bobbin.Script
