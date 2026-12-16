import Rule30.TrackChimeFrostGridStart

/-! Pointwise verification of the two opposed signals. Each register
is physically stored at the site whose raw voltage it samples. -/
namespace Rule30.TrackChime.Frost.Grid
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 500000

variable (p : CTS.Program) (w : Word) [layout : Layout p w]

theorem absent (t : Nat) (x : Int) (h : x< -↑t ∨ (x+↑t)%2=1) :
    (inRow p w t x).letter=none := by
  induction t generalizing x with
  | zero => change (seed p w x).letter=none;simp [seed,show x≠0 by omega]
  | succ t ih =>
    have g : x-1≠(t:Int) := by omega
    simp only [next,rule,deliver,front,decide_eq_false g,Bool.false_eq_true,if_false,
      ih (x+1) (by omega)]

theorem clear (t : Nat) (x : Int) (h : x≤ -↑t) :
    (inRow p w t x).reg=blankCell p := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    simp only [next,rule,store,absent _ _ t (x-1) (.inl (by omega)),
      absent _ _ t x (.inl (by omega)),ih (x-1) (by omega)]

def atBank (t : Nat) (x : Int) : Bank p :=
  ((inRow p w t x).reg,(inRow p w t (x-1)).reg)

theorem east (t : Nat) (x : Int) (h : (x+↑t)%2=0) (m : Mail p)
    (v : (inRow p w t x).letter=some m) :
    atBank p w (t+1) (x+1)=
      (cross (atBank p w t x) m (run (row p w) t x) (run (row p w) t (x-1))).1 := by
  have b := absent p w t (x-1) (.inr (by omega))
  simp only [atBank,Int.add_sub_cancel,next,rule,store,v,b,raw]
  rfl

theorem west (t : Nat) (x : Int) (h : x≤↑t) (m : Mail p)
    (v : (inRow p w t x).letter=some m) :
    (inRow p w (t+1) (x-1)).letter=
      some (cross (atBank p w t x) m (run (row p w) t x) (run (row p w) t (x-1))).2 := by
  have g : x-1-1≠(t:Int) := by omega
  simp only [next,rule,deliver,front,decide_eq_false g,Bool.false_eq_true,if_false,
    Int.sub_add_cancel,v,raw]
  rfl

def Correct (n i : Nat) :=
  atBank p w (n+i) (↑n-↑i)=bank p w n i ∧
  (inRow p w (n+i) (↑n-↑i)).letter=some (mail p w n i)

theorem along (n i : Nat) (g : Correct p w n i) :
    atBank p w (n+1+i) (↑(n+1:Nat)-↑i)=bank p w (n+1) i ∧
    (inRow p w (n+(i+1)) (↑n-↑(i+1:Nat))).letter=some (mail p w n (i+1)) := by
  have a := east p w _ _ (by omega) _ g.2
  have b := west p w _ _ (by omega) _ g.2
  rw [g.1,localStep] at a b
  rw [show n+1+i=n+i+1 by omega,show ↑(n+1:Nat)-(i:Int)=↑n-↑i+1 by omega,
    show n+(i+1)=n+i+1 by omega,show (n:Int)-↑(i+1:Nat)=↑n-↑i-1 by omega]
  exact ⟨a,b⟩

theorem plane (n i : Nat) : Correct p w n i := by
  have v (t : Nat) (a b : Nat) (h : a+b=t) : Correct p w a b := by
    induction t generalizing a b with
    | zero =>
      rw [show a=0 by omega,show b=0 by omega]
      exact ⟨rfl,rfl⟩
    | succ t ih =>
      constructor
      · cases a with
        | zero =>
          rw [atBank,clear _ _ _ _ (by omega),clear _ _ _ _ (by omega),cleared]
        | succ a => exact (along p w a b (ih a b (by omega))).1
      cases b with
      | zero =>
        simp only [Nat.add_zero,Int.natCast_zero,Int.sub_zero,start]
      | succ b => exact (along p w a b (ih a b (by omega))).2
  exact v _ _ _ rfl

end Rule30.TrackChime.Frost.Grid
