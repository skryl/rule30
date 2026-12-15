import Rule30.QuickStopFreeMapLayers

/-! Universal consequences of a finite initial profile.
At one profile the entire waiting orbit is forced. Others
break at tick 32 or 43 regardless of further initial data. -/
namespace Rule30.Quick.Stop.Free.Port.Map
open Port.Queue (Stable)

def Loss (x : Row) (t : Nat) :=
  (∀ u<t,run x u 3=idle u) ∧ (∀ u,reports x u ↔ u=t) ∧
  (∀ u,t≤u → ∃ d,d<34 ∧ run x (u+d) 3≠run x (u+d+11) 3) ∧ ¬recovers x

variable {x : Row} {i k t : Nat}

theorem loss (a : Primed x) (g : First (issued x) k) (h : arrival x k=t) : Loss x t := by
  rw [←h]
  obtain ⟨b,v,l⟩ := a.break_at g
  exact ⟨b,v,l,a.exact.1.mpr ⟨_,g.1⟩⟩

theorem Loss.unstable (l : Loss x t) : ¬Stable x := by
  intro s
  obtain ⟨d,_,v⟩ := l.2.2.1 t (Nat.le_refl _)
  rw [s,s,period] at v
  contradiction

theorem direct (h : Profile x i) (u : choose (i%128)≠0) :
    Loss x (11*choose (i%128)+10) := by
  have p : choice x 0=choose (i%128) := now h
  have g : First (issued x) 0 := ⟨decide_eq_true (by rwa [p]),by intro j e;omega⟩
  exact loss h.1 g (by rw [arrival,p,Nat.zero_add])

theorem renew (h : Profile x 682) : Neutral (run x 11) := by
  have e := enter h (by decide) enterCold
  have y := follow coldSteps e (Nat.le_refl _) (fun j m => by
    rw [h.1.clock m,Nat.mod_eq_of_lt m])
  obtain ⟨i,w⟩ := y
  obtain ⟨v,l,u⟩ := captured i
  rw [l] at w
  have p : delay x=0 := (now h).trans (by decide)
  exact (h.1.reset p).neutral (i:=⟨_,v⟩) w u

theorem frozen (h : Profile x 682) : Stable x := by
  intro t
  by_cases l : t<11
  · apply h.1.running (k:=1) _ l
    intro j e
    rw [show j=0 by omega,issued,show choice x 0=choose (682%128) from now h]
    decide
  have v := (renew h).running.1 (t-11)
  rw [←run_add,show 11+(t-11)=t by omega,idle,show (t-11)%11=t%11 by omega] at v
  exact v

theorem nextRound (h : Profile x i) (l : i<1024) (g : forced i=true) : Loss x 43 := by
  obtain ⟨b,r⟩ := enterSecond ⟨i,l⟩ g
  have e := enter h l r
  have y := follow secondSteps e (Nat.le_refl _) (fun j m => by
    rw [h.1.clock m,Nat.mod_eq_of_lt m])
  obtain ⟨a,w⟩ := y
  obtain ⟨v,p⟩ := exposed a
  have z : choice x 1=2 := (tap w v).trans p
  have q : First (issued x) 1 := by
    refine ⟨decide_eq_true (by rw [z];decide),?_⟩
    intro j m
    rw [show j=0 by omega,issued,show choice x 0=choose (i%128) from now h]
    exact decide_eq_false (fun u => u b)
  exact loss h.1 q (by rw [arrival,z])

theorem seven (h : Profile x 960) : ∀ j<7,issued x j=false := by
  have p (j : Nat) (l : j<7) (u : ∀ i<j,issued x i=false) : issued x j=false := by
    have y := follow slowSteps (enter h (by decide) enterSlow)
      (show 11*j≤66 by omega) (drive h.1 u)
    obtain ⟨i,w⟩ := y
    obtain ⟨r,v⟩ := missed ⟨j,l⟩ i
    have z : choice x j=0 := (tap w r).trans v
    rw [issued,z];decide
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih => intro l;exact p j l (fun i e => ih i e (by omega))

theorem lower (h : Profile x 960) (t : Nat) (l : t<109) : run x t 3=idle t := by
  by_cases g : ∃ k,issued x k=true
  · obtain ⟨k,e⟩ := earliest g
    have a : 7≤k := Nat.le_of_not_gt fun y => Bool.false_ne_true ((seven h k y).symm.trans e.1)
    have b := duration_two e
    exact (h.1.break_at e).1 t (by omega)
  exact h.1.running (k:=10) (fun i _ => Bool.eq_false_iff.mpr (fun e => g ⟨_,e⟩)) (by omega)

end Rule30.Quick.Stop.Free.Port.Map
