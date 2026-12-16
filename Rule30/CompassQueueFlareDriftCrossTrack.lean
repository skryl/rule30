import Rule30.CompassQueueFlareDriftCrossClock

/-! Two moving neighboring cells retain the right operand and the generated XNOR at every command. No inverse tape, padding cells or additional initial copies. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Scan (pairs zeros low high source)
open Duet (Cfg Word)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {a b c : Bool} {u v w : Word} {d f g : Cfg}

variable {r s k : Nat}
open Mill.Socket (load lhs rhs pinAt ready output received column deadline)

def trail (k n : Nat) := Mill.base k + 16 + (n:Int)

def parity : Nat → Bool
  | 0 => false
  | t+1 => parity t ^^ !bit (64+40*↑t)

theorem parityPeriod (n : Nat) : parity (286+n)=parity n := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [←Nat.add_assoc,parity,parity,ih,same (i:=64+40*↑(286+n:Nat)) (j:=64+40*↑n) (by omega)]

theorem parityAt (j : Nat) : parity (stamp j)=true := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    rwa [show stamp (j+1)=286+(286+stamp j) by unfold stamp;omega,parityPeriod,parityPeriod]

theorem east (k t : Nat) (a b : Bool) (z : Int) (l : trail k t<z) :
    run (board k a b) t z=run bare t z := by
  induction t generalizing z with
  | zero =>
    rw [run,board,Mill.Socket.load,if_neg (by unfold trail at l;unfold lhs Mill.Socket.off;simp;omega),
      if_neg (by unfold rhs;unfold trail at l;omega),run]
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by unfold trail at *;omega),
      ih z (by unfold trail at *;omega),ih _ (by unfold trail at *;omega)]

theorem raw (k t : Nat) (a b : Bool) :
    let z := trail k t
    let x := run (board k a b) t
    x z=(run bare t z ^^ b) ∧
      x (z-1)=(run bare t (z-1) ^^ (a ^^ (parity t && b))) := by
  induction t with
  | zero =>
    dsimp only [run]
    have y := literals k a b
    rw [show trail k 0-1=lhs k true by unfold lhs Mill.Socket.off trail;simp;omega,
      show trail k 0=rhs k by unfold rhs trail;simp,y.1,y.2.1,bare,bare,
      same (i:=38+rhs k) (j:=63) (by unfold rhs Mill.base;omega),
      same (i:=38+lhs k true) (j:=62) (by unfold lhs Mill.Socket.off Mill.base;simp;omega)]
    cases a <;> cases b <;> decide
  | succ t ih =>
    dsimp only at ih ⊢
    rw [show trail k (t+1)=trail k t+1 by unfold trail;omega,show trail k t+1-1=trail k t by omega,
      run,run,Rule30.step,Rule30.step,Rule30.step,Rule30.step,Int.add_sub_cancel,
      east _ _ _ _ (trail k t+1) (by omega),east _ _ _ _ (trail k t+1+1) (by omega),
      ih.1,ih.2,parity,Mill.Socket.orbit t (trail k t+1),
      same (i:=38+(trail k t+1)+39*↑t) (j:=64+40*↑t) (by unfold trail Mill.base;omega)]
    generalize run bare t (trail k t+1+1)=u
    generalize run bare t (trail k t-1)=v
    generalize run bare t (trail k t)=w
    generalize bit (64+40*↑t)=z
    generalize parity t=g
    cases a <;> cases b <;> cases g <;> cases z <;> simp [localRule,Bool.xor_assoc,Bool.xor_comm]

theorem contacts (k j : Nat) (a b : Bool) :
    let x := run (board k a b) (stamp j)
    let z := trail k (stamp j)
    x (z-1)=(!(a ^^ b)) ∧ x z=(!b) := by
  have r := raw k (stamp j) a b
  dsimp only at r ⊢
  rw [r.1,r.2,parityAt,Bool.true_and,Mill.Socket.orbit,Mill.Socket.orbit,
    same (i:=38+(trail k (stamp j)-1)+39*↑(stamp j)) (j:=62+40*50)
      (by unfold trail stamp Mill.base;omega),
    same (i:=38+trail k (stamp j)+39*↑(stamp j)) (j:=63+40*50)
      (by unfold trail stamp Mill.base;omega)]
  cases a <;> cases b <;> decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross
