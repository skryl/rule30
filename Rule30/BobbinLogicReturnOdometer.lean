import Rule30.BobbinLogicReel

/-! A fixed seven-residue positive word acts as a quinary adding
machine on the subtree of concatenated 29-cursor histories. At a
carry it reproduces exactly the original word. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Odometer
open Action (act below rep)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

def unit : Tape := [2,3,0,1,2,3,0]

def row (d : Digit) : Tape :=
  match d.val with
  | 0 => [0,0,1,2,2,0,2,4,4,4,1,1,1,4,4,4,4,3,3,2,4,3,0,1,4,4,2,2,0]
  | 1 => [2,1,1,2,1,0,2,4,4,4,1,1,1,4,4,4,4,3,3,2,4,3,0,1,4,4,2,2,0]
  | 2 => [4,3,2,2,3,1,3,2,4,4,1,4,1,4,4,4,4,3,3,4,4,3,0,1,4,4,2,2,0]
  | 3 => [1,3,4,2,4,1,3,4,4,4,1,0,4,4,4,4,4,3,4,0,0,3,1,1,4,4,2,2,0]
  | _ => [3,0,4,2,1,4,4,4,4,4,1,4,0,1,4,4,4,3,0,2,1,2,2,1,2,4,2,2,0]

theorem size (d : Digit) : (row d).length=29 := by decide +revert

theorem unique (i j : Digit) : row i=row j ↔ i=j := by decide +revert

theorem single (d : Digit) :
    Sends (row d) unit (row (d+1)) (if d=4 then unit else []) := by
  apply Reel.sound
  decide +revert +kernel

theorem digit (i : Digit) (n : Nat) :
    Sends (row i) (rep unit n) (row (phase (i.val+n))) (rep unit ((i.val+n)/5)) := by
  induction n with
  | zero =>
    rw [show phase (i.val+0)=i from (show ∀j : Digit,phase (j.val+0)=j by decide) i,
        show (i.val+0)/5=0 from Nat.div_eq_of_lt i.isLt]
    exact Sends.empty _
  | succ n ih =>
    have f := ih.join (single (phase (i.val+n)))
    rw [Action.rep.back,←Nat.add_assoc,phase.add]
    by_cases e : phase (i.val+n)=4
    · have g : (i.val+n)%5=4 := congrArg Fin.val e
      rw [if_pos e] at f
      rw [show (i.val+n+1)/5=(i.val+n)/5+1 by omega,Action.rep.back _ ((i.val+n)/5)]
      exact f
    have g : (i.val+n)%5≠4 := fun a => e (Fin.ext a)
    rw [if_neg e,List.append_nil] at f
    rw [show (i.val+n+1)/5=(i.val+n)/5 by omega]
    exact f

def encode : Nat → Nat → Tape
  | 0,_ => []
  | k+1,n => row (phase n)++encode k (n/5)

theorem length (k n : Nat) : (encode k n).length=29*k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [encode,List.length_append,size,ih,Nat.mul_succ,Nat.add_comm]

theorem add (k x n : Nat) (b : x<5^k) :
    Sends (encode k x) (rep unit n) (encode k (x+n)) (rep unit ((x+n)/5^k)) := by
  induction k generalizing x n with
  | zero =>
    rw [Nat.pow_zero] at b
    rw [show x=0 by omega,Nat.zero_add,Nat.pow_zero,Nat.div_one]
    exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [Nat.pow_succ'] at b
    have a := digit (phase x) n
    have q := ih (x/5) (((phase x).val+n)/5) ((Nat.div_lt_iff_lt_mul (by decide)).mpr
      (by rw [Nat.mul_comm];exact b))
    have e : phase ((phase x).val+n)=phase (x+n) := by
      apply Fin.ext
      exact Nat.mod_add_mod x 5 n
    have t : x/5+((phase x).val+n)/5=(x+n)/5 := by
      change x/5+(x%5+n)/5=_;omega
    have r := a.thenRun q
    rw [e,t,Nat.div_div_eq_div_mul,←Nat.pow_succ'] at r
    exact r

theorem divide (k n : Nat) :
    Sends (encode k 0) (rep unit n) (encode k n) (rep unit (n/5^k)) := by
  simpa using add k 0 n (Nat.pow_pos (by decide))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Odometer
