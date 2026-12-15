import Rule30.CompassBellCrestSelectorGateContact

namespace Rule30.HiddenTile.Difference.Gate
open Ruler (frame)
open Station (four)

def target (a b : Bool) (i : Nat) :=
  if i<17 then (word a b).testBit (17-i) else decide (i%2=1)

def rewind (a b : Bool) (t : Nat) : Nat → Nat → Bool
  | 0 => target a b
  | u+1 => fun i => (ladder t (rewind a b (t+1) u) (i+1)).1

def Lower (x : Row) (k n : Nat) (a b : Bool) :=
  ∀ i : Nat,x (gate k n-↑i-1)=rewind a b 0 (stop k n) i

variable {x : Row} {w : List Bool} {k : Nat} {a b : Bool}

theorem trace (e : Calibrated x k w) (l : Lower x k w.length a b) (h : k≤w.count true)
    (t u : Nat) (eq : t+u=stop k w.length) :
    ∀ i : Nat,frame x t (gate k w.length-↑i-1)=rewind a b t u i := by
  induction t generalizing u with
  | zero =>
    rw [Ruler.origin,show u=stop k w.length by omega]
    exact l
  | succ t ih =>
    have z := ih (u+1) (by omega)
    exact recover (shield e h (by omega)) (y:=rewind a b (t+1) u) z

theorem ready (e : Calibrated x k w) (l : Lower x k w.length a b) (h : k≤w.count true) :
    Ready (run x (stop k w.length)) a b := by
  have z := trace e l h (stop k w.length) 0 rfl
  constructor
  · intro i hi
    have f := z (-i-15).toNat
    rw [frame,gate,show -14-↑(stop k w.length)-↑(-i-15).toNat-1+↑(stop k w.length)=i by
      omega,rewind,target,if_neg (by omega)] at f
    rw [f]
    by_cases p : i%2=0
    · rw [decide_eq_true p,decide_eq_true (by omega)]
    rw [decide_eq_false p,decide_eq_false (by omega)]
  intro i hi
  have f := z (49-i)
  rw [frame,gate,show (-14:Int)-↑(stop k w.length)-↑(49-i)-1+↑(stop k w.length)= -64+↑i
    by omega,rewind] at f
  have g : ∀a b,∀i : Fin 50,target a b (49-i.val)=(pad a b).testBit i.val := by decide +kernel
  exact f.trans (g a b ⟨i,hi⟩)

theorem tail (t u i : Nat) (hi : 17+3*u≤i) :
    rewind a b t u i=decide ((i+u)%2=1) := by
  induction u generalizing i t with
  | zero =>
    rw [rewind,target,if_neg (by omega),Nat.add_zero]
  | succ u ih =>
    let j := i-3
    have l : 17+3*u≤j := by unfold j;omega
    have h : i=j+3 := by unfold j;omega
    let y := rewind a b (t+1) u
    let f := decide ((j+u)%2=1)
    have aa : y j=f := ih _ _ l
    have c : y (j+1)=(!f) := by
      unfold y f
      rw [ih _ _ (by omega)]
      by_cases e : (j+u)%2=1
      · rw [decide_eq_true e,decide_eq_false (by omega)];rfl
      rw [decide_eq_false e,decide_eq_true (by omega)];rfl
    have d : y (j+2)=f := by
      unfold y f
      rw [ih _ _ (by omega),show (j+2+u)%2=(j+u)%2 by omega]
    have e : y (j+3)=(!f) := by
      unfold y
      rw [ih _ _ (by omega),show (j+3+u)%2=(j+1+u)%2 by omega,← ih (t+1) (j+1) (by omega)]
      exact c
    change (ladder t y (i+1)).1=_
    rw [h,ladder,ladder,ladder,ladder,e,d,c,aa,four]
    unfold f
    rw [show (j+3+(u+1))%2=(j+u)%2 by omega]

end Rule30.HiddenTile.Difference.Gate
