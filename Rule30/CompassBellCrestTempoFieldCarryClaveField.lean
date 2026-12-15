import Rule30.CompassBellCrestTempoFieldCarryClaveRead

/-! A redundant encoding permits removing any candidate and continuing to later commands. The inverse installs the literal bits at the first tap. The second tap and the alarm are computed by the orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
open Pulse (Word)
open Rule30.HiddenTile


def track (w : Word) : Nat → Nat → Bool
  | 0,t => run base t 1
  | 1,t => run base t 0 ^^ letter w t
  | i+2,t => track w (i+1) (t+1) ^^ (track w (i+1) t || track w i t)

def ideal (w : Word) (t : Nat) (i : Int) :=
  if i≤1 then track w (1-i).toNat t else run base t i

def alter (x : Row) (j : Int) (b : Bool) (i : Int) :=
  if i=j then x i ^^ b else x i

variable {w : Word} {t j i k : Nat}

theorem before (w : Word) (t : Nat) (i : Int) (l : i≤1) :
    ideal w t i=track w (1-i).toNat t := if_pos l

theorem west (w : Word) (t n : Nat) :
    ideal w t (1-↑n)=track w n t := by
  rw [before _ _ _ (by omega),show (1-(1-↑n):Int).toNat=n by omega]

theorem zero (w : Word) (t : Nat) :
    ideal w t 0=(run base t 0 ^^ letter w t) := rfl

theorem east (w : Word) (t : Nat) (i : Int) (l : 1≤i) :
    ideal w t i=run base t i := by
  by_cases a : i=1
  · subst i;rfl
  exact if_neg (by omega)

theorem boundary (w : Word) (t : Nat) (i : Int) (l : i≤0) :
    Rule30.step (ideal w t) i=ideal w (t+1) i := by
  let n := (-i).toNat
  rw [Rule30.step,localRule,
    show i-1=1-↑(n+2:Nat) by unfold n;omega,
    show i+1=1-↑n by unfold n;omega,
    show i=1-↑(n+1:Nat) by unfold n;omega,west,west,west,west,track]
  simp

theorem carried (w : Word) (t : Nat) :
    Rule30.step (ideal w t)=alter (ideal w (t+1)) 1 (letter w t) := by
  funext i
  by_cases a : i≤0
  · rw [boundary _ _ _ a,alter,if_neg (by omega)]
  by_cases b : i=1
  · subst i
    rw [Rule30.step,localRule,show (1:Int)-1=0 by decide,zero,
      east _ _ _ (by omega),east _ _ _ (by omega),alter,if_pos rfl,
      east _ _ _ (by omega),run,Rule30.step,localRule]
    exact Bool.xor_right_comm _ _ _
  rw [Rule30.step,localRule,east _ _ _ (by omega),east _ _ _ (by omega),
    east _ _ _ (by omega),alter,if_neg b,east _ _ _ (by omega)]
  rfl

theorem cancel (x : Row) (i : Int) (a b : Bool) :
    alter (alter x i a) i b=alter x i (a^^b) := by
  funext j
  unfold alter
  split <;> simp [Bool.xor_assoc]

theorem unchanged (x : Row) (i : Int) : alter x i false=x := by
  funext j;simp [alter]

theorem kept (l : letter w t=false) :
    Rule30.step (ideal w t)=ideal w (t+1) := by rw [carried,l,unchanged]

theorem actual (w : Word) (h : ∀i,i<t → letter w i=false) :
    run (ideal w 0) t=ideal w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih (fun i l => h _ (by omega)),kept (h t (by omega))]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
