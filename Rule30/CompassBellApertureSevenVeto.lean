import Rule30.CompassBellApertureSevenRange

/-!
The passing disturbance presents an actual request every seven
ticks. All of them receive a veto until the final attempt.
-/
namespace Rule30.Watched.Control.Seven.Edge

def Attempts (s : Row) (n : Nat) :=
  ∀ j<n,run s (7*j+6) 1=false ∧ run s (7*j+6) 2=decide (j+1<n)

private theorem view {x t : Nat} (a : First (row x) t) (j : Nat) (l : 7*j<t) :
    run (row x) (7*j+6)=state 6 (act 5 (current x j)) := by
  induction j generalizing t x with
  | zero =>
    have e : x.testBit 0=false := Bool.eq_false_iff.mpr
      (fun u => a.2 0 (by omega) ((gate x).mpr u))
    change run (row x) 6=_
    rw [row,run,run,run,run,run,run,run,one _ _ (fun _ => e)]
    iterate 5 rw [one _ _ (by intro;omega)]
    rfl
  | succ j ih =>
    have e : x.testBit 0=false := Bool.eq_false_iff.mpr
      (fun u => a.2 0 (by omega) ((gate x).mpr u))
    rw [show 7*(j+1)+6=7+(7*j+6) by omega,run_add,(pulse e).eq]
    have v : First (row (update x)) (t-7) := by
      rw [←(pulse e).eq]
      constructor
      · rw [←run_add,show 7+(t-7)=t by omega];exact a.1
      intro i z
      rw [←run_add]
      exact a.2 _ (by omega)
    exact ih v (by omega)

private theorem last : Attempts (row (extend stone)) 10 := by
  have z : ∀ j : Fin 10,
      (act 5 (current (extend stone) j.val)).testBit 0=false ∧
      (act 5 (current (extend stone) j.val)).testBit 1=decide (j.val+1<10) := by
    decide +kernel
  intro i h
  have a : First (row (extend stone)) 70 := delay (x:=stone) rfl 1
  rw [view a i (by omega),edge,show (2:Int)=1+↑(1:Nat) by decide,right]
  exact z ⟨i,h⟩

private theorem close {x : Nat} (a : x%2^67=stone) :
    Attempts (row (extend x)) 10 := by
  have h : Match (extend x) (extend stone) (67+15) := Match.same (Motion.combine a 15 brick)
  have e (i : Int) (l : i≤82) : row (extend x) i=row (extend stone) i := by
    by_cases b : i≤0
    · rw [row,row,left _ _ b,left _ _ b]
    obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
    rw [row,row,right,right,h _ (by omega)]
  intro j l
  rw [cone (m:=82) e _ 1 (by omega),cone (m:=82) e _ 2 (by omega)]
  exact last j l

private theorem prior {x t : Nat} (a : First (row x) t) (j : Nat) (l : 7*j+6<t) :
    run (row (extend x)) (7*j+6) 1=false ∧ run (row (extend x)) (7*j+6) 2=true := by
  have g (i : Nat) (b : i<t) : Live i (run (row x) i) := by
    induction i with
    | zero => exact ⟨fun _ z => left _ _ z,a.2 _ b⟩
    | succ i ih => exact ⟨restores (ih (by omega)),a.2 _ b⟩
  have p := g _ l
  rw [laid,FeedRail.moved,FeedRail.shift,FeedRail.shift,p.stable _ (by decide),
    p.stable _ (by decide),wall,wall,show (7*j+6)%7=6 by omega]
  exact ⟨rfl,rfl⟩

theorem requests {x : Nat} (h : x%2^67=stone) (n : Nat) :
    Attempts (row (train n x)) (10*n) := by
  induction n generalizing x with
  | zero => intro j z;omega
  | succ n ih =>
    intro j l
    by_cases u : j<10*n
    · rw [decide_eq_true (by omega : j+1<10*(n+1))]
      exact prior (delay h n) j (by omega)
    cases n with
    | zero => exact close h j l
    | succ n =>
      obtain ⟨z,p,g⟩ := travel h
      rw [←train_step,show 7*j+6=70+(7*(j-10)+6) by omega,run_add,(transport _ g).eq,
        show decide (j+1<10*(n+1+1))=decide ((j-10)+1<10*(n+1)) by
          apply Bool.eq_iff_iff.mpr;simp;omega]
      exact ih p (j-10) (by omega)

theorem ongoing {n : Nat} {s : Row}
    (h : ∀ i : Int,i≤0 → s i=wall 0 i)
    (p : ∀ j : Nat,j<reach n → s (1+↑j)=(train n stone).testBit j) :
    Attempts s (10*n) := by
  let m := reach n+70*n
  let k := capture s m/2^reach n
  have z : Match (capture s m) (train n stone) (reach n) := by
    intro i l
    exact (captured s m i (by unfold m;omega)).trans (p i l)
  have v := z.clip
  rw [Nat.mod_eq_of_lt (bounded n)] at v
  have a : capture s m=train n (stone+2^67*k) := by
    rw [appendHigh,←v,Nat.mod_add_div]
  have e (i : Int) (l : i≤m) : s i=row (train n (stone+2^67*k)) i := by
    rw [←a]
    by_cases b : i≤0
    · rw [row,left _ _ b,h i b]
    obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
    rw [row,right,captured _ _ _ (by omega)]
  intro j l
  rw [cone e _ 1 (by unfold m reach;omega),cone e _ 2 (by unfold m reach;omega)]
  exact requests (x:=stone+2^67*k) (by rw [Nat.add_mul_mod_self_left];rfl) n j l

end Rule30.Watched.Control.Seven.Edge
