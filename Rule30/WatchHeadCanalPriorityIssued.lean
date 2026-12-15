import Rule30.WatchHeadCanalPriorityTap
import Rule30.WatchHeadCanalProtection

/-! The signal is caused by the generator inspection. It can arrive
after the generated mark. Every edit of the generated tap from write
through marked read leaves that arrival unchanged. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Priority.Copy

def dispatch (a : Bool) := 54+delay a
def deadline (n : Nat) (a : Bool) := dispatch a+129*n

variable (n : Nat) (a b : Bool)

theorem issued (h : a=true ∨ b=true) : Pulse (run (board n a b) (dispatch a)) (site n) := by
  have e := (emit n a b b (by simpa using h) 0).2
  rw [dispatch,run_add,actual]
  simpa only [Int.natCast_zero,Int.mul_zero,Int.sub_zero,Nat.mul_zero,Nat.add_zero] using e

theorem timing (l : 428≤n) (h : a=true ∨ b=true) :
    dispatch a<2*birth a ∧ 2*birth a≤2*total a b ∧ 2*total a b<deadline n a ∧
    Watched.Control.First (board n a b) (deadline n a) := by
  refine ⟨?_,?_,?_,fires (first n a b h n)⟩
  all_goals cases a <;> cases b <;> simp [dispatch,delay,birth,total,deadline] at * <;> omega

theorem protectedSuffix (h : a=true ∨ b=true) (t : Nat)
    (l : dispatch a≤t) (u : t≤deadline n a) {y : Row}
    (q : ∀ i≤site n+104, run (board n a b) t i=y i) :
    Watched.Control.First y (deadline n a-t) := by
  unfold deadline at u ⊢
  rw [show dispatch a+129*n-t=129*n-(t-dispatch a) by omega]
  apply fires
  apply ((issued n a b h).protect (y:=y) (t:=t-dispatch a) n (by omega) _).1
  rw [←run_add,show dispatch a+(t-dispatch a)=t by omega]
  exact q

theorem immutable (h : a=true ∨ b=true) (l : 428≤n) (t : Nat)
    (q : 2*birth a≤t) (r : t≤2*total a b) (v : Bool) :
    Watched.Control.First
      (trial (run (board n a b) t) ((sender n a b).tap 10+↑t) v)
      (deadline n a-t) := by
  obtain ⟨e,_,f,_⟩ := timing n a b l h
  apply protectedSuffix n a b h _ (by omega) (by omega)
  intro i g
  have u : 104<2*birth a := by cases a <;> decide
  rw [trial,focus,if_neg (by unfold channel;omega)]

theorem counterfactual (h : a=true ∨ b=true) (l : 428≤n) (v : Bool) :
    let c := sender n a b
    let changed := fun t => trial (run c.x t) (c.tap 10+↑t) v
    Watched.Control.First (changed (2*birth a)) (deadline n a-2*birth a) ∧
    Watched.Control.First (changed (2*total a b)) (deadline n a-2*total a b) := by
  have q := (timing n a b l h).2.1
  exact ⟨immutable n a b h l _ (Nat.le_refl _) q v,immutable n a b h l _ q (Nat.le_refl _) v⟩

set_option Elab.async false
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem asleep : inspect sleeps 377 0 (fuel (tape false false))=true := by
  decide +kernel

theorem locked : Locked (run (board n false false) 377) (site n) 377 := by
  obtain ⟨q,y,e,r⟩ := inspected asleep (site n)
  rw [sleeps,decide_eq_true_eq] at e
  refine ⟨q.2,y%2^11,e,?_⟩
  intro i hi
  rw [board,r,upper,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]

theorem fixedNegative (t : Nat) (h : 377≤t) (v : Bool) :
    ¬Watched.alarm.eventually (trial (run (board n false false) t)
      ((sender n false false).tap 10+↑t) v) := by
  apply absent (n:=n)
  have u : site n+11<(sender n false false).tap 10+↑t := by
    rw [focus,channel];omega
  have e := (locked n).outside (t-377) u v
  rwa [←run_add,show 377+(t-377)=t by omega] at e

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Priority.Copy
