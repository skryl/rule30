import Rule30.WatchHeadCanalProtection

/-! A late change on a moving ray can be immaterial even if made
before local dispatch. Combine the finite light cone to the first
packet or lock with permanent protection after that point. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

variable {x y : Row} {b j : Int} {t k n : Nat}

private theorem sameBelow (q : ∀ i≤b, x i=y i) (u : Nat) (i : Int) (a : i+↑u≤b) :
    run x u i=run y u i := by
  induction u generalizing i with
  | zero => exact q _ (by omega)
  | succ u ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem retained (h : Pulse (run x k) b)
    (q : First x (b-41*↑n) (k+129*n)) (l : t≤k+129*n)
    (w : b+104<j) (u : b+16+↑k<j+↑t) (v : Bool) :
    First (trial (run x t) j v) (b-41*↑n) (k+129*n-t) := by
  by_cases a : k≤t
  · have f := h.outside n (t:=t-k) (by omega) w v
    rwa [←run_add,show k+(t-k)=t by omega,show 129*n-(t-k)=k+129*n-t by omega] at f
  let y := trial (run x t) j v
  have g : ∀ i≤j-1, run x t i=y i := by
    intro i p
    rw [show y=trial (run x t) j v from rfl,trial,if_neg (by omega)]
  have p : Pulse (run y (k-t)) b := by
    apply h.copy
    intro i c
    rw [show k=t+(k-t) by omega,run_add,Nat.add_sub_cancel_left]
    exact sameBelow g (k-t) i (by omega)
  have z := (p.arrival n).1
  rw [show k+129*n-t=(k-t)+129*n by omega]
  refine ⟨by rw [run_add];exact z.1,?_⟩
  intro i e
  by_cases m : i<k-t
  · have r := q.2 (t+i) (by omega)
    rw [run_add,hit,sameBelow g i _ (by omega),sameBelow g i _ (by omega)] at r
    exact r
  rw [show i=(k-t)+(i-(k-t)) by omega,run_add]
  exact z.2 _ (by omega)

theorem retainedLock (h : Locked (run x k) b k) (q : Off x b)
    (w : b+11<j) (u : b+11+↑k<j+↑t) (v : Bool) :
    Off (trial (run x t) j v) b := by
  by_cases a : k≤t
  · have f := h.outside (t-k) w v
    rwa [←run_add,show k+(t-k)=t by omega] at f
  let y := trial (run x t) j v
  have g : ∀ i≤j-1, run x t i=y i := by
    intro i p
    rw [show y=trial (run x t) j v from rfl,trial,if_neg (by omega)]
  have p : Off (run y (k-t)) b := by
    apply (h.protect (y:=run y (k-t)) 0 _).forever
    intro i c
    rw [run,show k=t+(k-t) by omega,run_add,Nat.add_sub_cancel_left]
    exact sameBelow g (k-t) i (by omega)
  intro n i
  by_cases m : i<k-t
  · have r := q n (t+i)
    rw [run_add,hit,sameBelow g i _ (by omega),sameBelow g i _ (by omega)] at r
    exact r
  rw [show i=(k-t)+(i-(k-t)) by omega,run_add]
  exact p n _

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
