import Rule30.DoubleRelayFerryView

/-!
Explicit trajectories on the two independent natural operands. After
the first depletion, the credit increases by one at every launch.
A reversal at any transfer increment changes every later direction.
-/
namespace Rule30.Two.Ferry
open Recurrent Feedback.Wall
open Choice (board center distance pointer returned)

def job (x y k : Nat) : Job :=
  if k≤min x y then .pair (x-k) (y-k) else .send (max x y-k) (k-min x y)

theorem job_step (x y k : Nat) (h : k<max x y) :
    job x y (k+1)=(job x y k).next := by
  by_cases p : k<min x y
  · rw [job,job,if_pos (by omega),if_pos (by omega)]
    conv => rhs;rw [show x-k=(x-(k+1))+1 by omega,show y-k=(y-(k+1))+1 by omega]
    rfl
  by_cases u : k=min x y
  · rw [job,job,if_neg (by omega),if_pos (by omega)]
    cases e : x-k <;> cases f : y-k <;> simp only [Job.next] <;> first | omega | congr 1 <;> omega
  rw [job,job,if_neg (by omega),if_neg (by omega),Job.next]
  congr 1 <;> omega

theorem pick_step (x y k : Nat) (g : Bool) (h : k<max x y) :
    pointer x y g (k+1)=(job x y k).pick (pointer x y g k) := by
  by_cases p : k≤min x y
  · rw [job,if_pos p];exact Choice.phase_succ _ _ _ _ h
  rw [job,if_neg p,Job.pick,pointer,pointer,if_neg p,if_neg (by omega)]

variable {r : Row} {g : Bool} {x y d n q : Nat}

theorem Ready.path (a : Ready r (max x y) (.pair x y) g d) (k : Nat) (h : k≤max x y) :
    Ready (frame r (80*k)) (max x y-k) (job x y k) (pointer x y g k) d ∧
    run (board r (max x y) d) (1040*k)=board (frame r (80*k)) (max x y-k) d := by
  induction k with
  | zero => simp [job,pointer,frame_zero,a,run]
  | succ k ih =>
    obtain ⟨p,u⟩ := ih (by omega)
    rw [show max x y-k=(max x y-(k+1))+1 by omega] at p u
    rw [pick_step _ _ _ _ (by omega),job_step _ _ _ (by omega),Nat.mul_succ,frame_add,
      Nat.mul_succ,run_add,u,Choice.turn]
    exact ⟨p.next,rfl⟩

theorem Ready.transfer (a : Ready r n (.send n q) g d) (i : Nat) (h : i≤n) :
    Ready (frame r (80*i)) (n-i) (.send (n-i) (q+i)) g d ∧
    run (board r n d) (1040*i)=board (frame r (80*i)) (n-i) d := by
  induction i with
  | zero => simp [frame_zero,a,run]
  | succ i ih =>
    obtain ⟨p,u⟩ := ih (by omega)
    rw [show n-i=(n-(i+1))+1 by omega] at p u
    rw [Nat.mul_succ,frame_add,Nat.mul_succ,run_add,u,Choice.turn]
    exact ⟨p.next,rfl⟩

/-- The altered output is followed by a whole legal trajectory for
either direction. The credit grows for all n remaining transfers. -/
theorem Ready.redirect (a : Ready r (n+1) (.send (n+1) q) g d) (f : Bool) :
    let z := payRow r n d f
    let b := g ^^ f
    receiver z (center (n+1) d)=b ∧
    View ((Job.send (n+1) q).due b) z ∧
    (∀ i≤n, View ((Job.send (n-i) (q+1+i)).source b) (run z (516+1040*i))) ∧
    View ((Job.send 0 (q+1+n)).finish b) (run z (516+1040*n+8)) ∧
    (∀ t, detector.fires (run z t) ↔ 524+t=Choice.time (n+1) d ∧ b=false) := by
  have h : receiver (payRow r n d f) (center (n+1) d)=(g ^^ f) := (a.chosen f).2.2
  have p : Ready (returned r false f) n (.send n (q+1)) (g ^^ f) d := by
    have k := a.afterPay f
    rw [h] at k
    exact k
  dsimp only
  refine ⟨h,?_,?_,?_,a.payAlarm f⟩
  · rw [← h];exact .pay a rfl f
  · intro i l
    obtain ⟨w,e⟩ := p.transfer i l
    rw [run_add,resume,e];exact .start w
  obtain ⟨w,e⟩ := p.transfer n (by omega)
  rw [Nat.sub_self] at w e
  rw [run_add,run_add,resume,e]
  exact w.done

theorem Ready.midpoint (a : Ready r (q+1) (.send (q+1) q) g d) (f : Bool) :
    let z := payRow r q d f
    let b := g ^^ f
    View ⟨.pay b,q,q⟩ z ∧
    View ⟨.move b,if b then q else q+1,if b then q+1 else q⟩ (run z 516) ∧
    View ⟨endPC b,if b then 0 else 2*q+1,if b then 2*q+1 else 0⟩
      (run z (516+1040*q+8)) ∧
    (detector.eventually z ↔ b=false) := by
  obtain ⟨_,w,u,v,s⟩ := a.redirect f
  have l := u 0 (by omega)
  dsimp only
  simp only [Job.due,Job.left,Job.credit,Nat.add_sub_cancel,ite_self] at w
  simp only [Job.source,Nat.sub_zero,Nat.mul_zero,Nat.add_zero] at l
  rw [show q+1+q=2*q+1 by omega] at v
  refine ⟨w,l,v,?_⟩
  constructor
  · rintro ⟨t,e⟩;exact ((s t).mp e).2
  intro e
  refine ⟨Choice.time (q+1) d-524,(s _).mpr ⟨?_,e⟩⟩
  rw [Choice.later];omega

/-- Any input of odd difference at least three has a pay instruction
where the two full register values agree. -/
theorem balance (x y q : Nat) (g : Bool) (p : 0<q) (h : max x y=min x y+2*q+1) :
    let k := min x y+q
    let d := padding x y
    ∃ r, Ready r (q+1) (.send (q+1) q) (decide (y<x)) d ∧
      run (install x y g) (1040*k)=board r (q+1) d := by
  obtain ⟨a,b⟩ := (compiled x y g).path (min x y+q) (by omega)
  rw [job,if_neg (by omega),pointer,if_neg (by omega),
      show min x y+q-min x y=q by omega] at a
  rw [show max x y-(min x y+q)=q+1 by omega] at a b
  exact ⟨_,a,b⟩

end Rule30.Two.Ferry
