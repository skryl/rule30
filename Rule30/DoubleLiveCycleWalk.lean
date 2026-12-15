import Rule30.DoubleLiveCycle

/-!
Follow the moving continuation for any number of individual
instructions. The same mass is transferred back and forth. Both
zero tests return every four periods, with no reload.
-/
namespace Rule30.Two.LiveCycle
open Rotor.Front.Pair.Compass.Growth.Counter

variable {n : Nat} {p : Stop.Visit} {x : Row} {r : Int}

theorem Ring.walk (h : Ring n p x r) (b : n%2=1) (k : Nat) :
    let q := layout n
    let v := iterateSource (Stop.next q 0) p k
    ∃ t, k≤t ∧ Stop.time q 0 p+t=Stop.time q 0 v ∧
      Ring n v (run x t) (r+↑t) ∧
      iterateSource (step program) (late (Stop.report q 0 p)) k=late (Stop.report q 0 v) := by
  induction k generalizing p x r with
  | zero =>
    dsimp only [iterateSource]
    exact ⟨0,by omega,rfl,by simpa only [run,Int.natCast_zero,Int.add_zero] using h,rfl⟩
  | succ k ih =>
    obtain ⟨v,l,u,f,e⟩ := ih h.next.2
    obtain ⟨w,g,_⟩ := Stop.advance _ _ h.valid h.active
    let d := Stop.cost (layout n) 0 p
    dsimp only [iterateSource]
    refine ⟨d+v,by unfold d;omega,?_,?_,?_⟩
    · rw [← Nat.add_assoc,show Stop.time (layout n) 0 p+d=_ from g,u]
    · rw [run_add,Int.natCast_add,← Int.add_assoc]
      exact f
    rw [h.again b]
    exact e

private theorem together {A : Type} (f : A → A) (s : A) (k l : Nat) :
    iterateSource f s (k+l)=iterateSource f (iterateSource f s k) l := by
  induction k generalizing s with
  | zero => rw [Nat.zero_add,iterateSource]
  | succ k ih => rw [Nat.succ_add,iterateSource,iterateSource,ih]

private theorem leg (n a : Nat) (o : Bool) :
    let q := layout n
    iterateSource (Stop.next q 0) (.move a o (q.start 0)) (2*n+1)=
      (if o then .move (a+1) false (q.start 0) else .move a true (q.start 0)) := by
  let q := layout n
  have shift (s k : Nat) (l : s+k=q.finish 0) :
      iterateSource (Stop.next q 0) (.move a o s) (k+1)=
      (if o then .move (a+1) false (q.start 0) else .move a true (q.start 0)) := by
    induction k generalizing s with
    | zero =>
      rw [iterateSource,iterateSource,Stop.next,if_pos (show s=q.finish 0 from l)]
      cases o <;> rfl
    | succ k ih =>
      rw [iterateSource,Stop.next,if_neg (by omega)]
      exact ih _ (by omega)
  exact shift _ _ (q.size 0).symm

theorem turns (n a k : Nat) :
    iterateSource (Stop.next (layout n) 0) (start n a) ((4*n+2)*k)=start n (a+k) := by
  induction k with
  | zero => rw [Nat.mul_zero,iterateSource,Nat.add_zero]
  | succ k ih =>
    rw [Nat.mul_succ,together,ih,show 4*n+2=2*n+1+(2*n+1) by omega,together,
      start,leg n _ true]
    simp only [if_true]
    rw [leg n _ false]
    rfl

theorem Ring.repeated {a : Nat} (h : Ring n (start n a) x r) (b : n%2=1) (k : Nat) :
    let q := layout n
    let d := q.period 0*(4*k)
    Ring n (start n (a+k)) (run x d) (r+↑d) ∧
      iterateSource (step program) ⟨.drain,n,0⟩ ((4*n+2)*k)=⟨.drain,n,0⟩ := by
  obtain ⟨t,_,g,f,e⟩ := h.walk b ((4*n+2)*k)
  rw [turns] at g f e
  rw [start_report,start_report] at e
  have u : Stop.launch 0 (a+k) true=Stop.launch 0 a true+4*k := by
    simp [Stop.launch];omega
  have v : t=(layout n).period 0*(4*k) := by
    rw [start,start,Stop.time,Stop.time,u,Nat.mul_add] at g
    omega
  subst t
  exact ⟨f,e⟩

/-- After each full outward leg the opposite test begins at three
periods. All the intermediate single-tick transfers are in the walk. -/
theorem Ring.opposite {a : Nat} (h : Ring n (start n a) x r) (b : n%2=1) :
    let q := layout n
    let d := q.period 0*3
    Ring n (.move (a+1) false (q.start 0)) (run x d) (r+↑d) ∧
      iterateSource (step program) ⟨.drain,n,0⟩ (2*n+1)=⟨.back false,0,n⟩ := by
  obtain ⟨t,_,g,f,e⟩ := h.walk b (2*n+1)
  have z : iterateSource (Stop.next (layout n) 0) (start n a) (2*n+1)=
      .move (a+1) false ((layout n).start 0) := leg n a true
  rw [z] at g f e
  have u : Stop.launch 0 (a+1) false=Stop.launch 0 a true+3 := by
    simp [Stop.launch];omega
  have v : t=(layout n).period 0*3 := by
    rw [start,Stop.time,Stop.time,u,Nat.mul_add] at g
    omega
  subst t
  refine ⟨f,?_⟩
  rw [start_report] at e
  change iterateSource (step program) (late ⟨.test true false,n,0⟩) _=_
  rw [e]
  simp [late,cycling,Stop.report,Stop.state,Stop.odd,(layout n).size,
    Nat.add_sub_cancel_left,b]
  exact ⟨b,rfl⟩

end Rule30.Two.LiveCycle
