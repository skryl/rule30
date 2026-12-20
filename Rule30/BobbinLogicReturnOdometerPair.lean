import Rule30.BobbinLogicReturnOdometerCode

/-! An adding machine made from two residues. Every address digit
may wait independently for any even number of sweeps. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Odometer.Pair
open Action (act below rep)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

def cell : Tape := [0,1]
def bridge : Tape := [4,2,2,0]
def tail (i : Digit) := (row i).take 25
def code (i : Digit) := bridge++tail i

theorem transfer : Sends bridge cell bridge unit := by
  apply Reel.sound
  decide +kernel

theorem cut (i : Digit) : row i=tail i++bridge := by decide +revert

theorem finish (i : Digit) :
    Sends (tail i) unit (tail (i+1)) (if i=4 then cell else []) := by
  apply Reel.sound
  decide +revert +kernel

theorem increment (i : Digit) :
    Sends (code i) cell (code (i+1)) (if i=4 then cell else []) :=
  transfer.thenRun (finish i)

theorem pending (m : Nat) :
    Sends (List.replicate (2*m) 0) cell (List.replicate (2*m) 0) cell := by
  induction m with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    rw [Nat.mul_succ,←List.replicate_append_replicate]
    exact ih.thenRun (show Sends [0,0] cell [0,0] cell from ⟨rfl,rfl⟩)

def slot (m : Nat) (i : Digit) := List.replicate (2*m) 0++code i

theorem step (m : Nat) (i : Digit) :
    Sends (slot m i) cell (slot m (i+1)) (if i=4 then cell else []) :=
  (pending m).thenRun (increment i)

theorem digit (m : Nat) (i : Digit) (n : Nat) :
    Sends (slot m i) (rep cell n) (slot m (phase (i.val+n))) (rep cell ((i.val+n)/5)) := by
  induction n with
  | zero =>
    rw [show phase (i.val+0)=i from (show ∀j : Digit,phase (j.val+0)=j by decide) i,
        show (i.val+0)/5=0 from Nat.div_eq_of_lt i.isLt]
    exact Sends.empty _
  | succ n ih =>
    have a := ih.join (step m (phase (i.val+n)))
    rw [Action.rep.back,←Nat.add_assoc,phase.add]
    by_cases e : phase (i.val+n)=4
    · have g : (i.val+n)%5=4 := congrArg Fin.val e
      rw [if_pos e] at a
      rw [show (i.val+n+1)/5=(i.val+n)/5+1 by omega,Action.rep.back _ ((i.val+n)/5)]
      exact a
    have g : (i.val+n)%5≠4 := fun v => e (Fin.ext v)
    rw [if_neg e,List.append_nil] at a
    rw [show (i.val+n+1)/5=(i.val+n)/5 by omega]
    exact a

def timed : List Nat → Nat → Tape
  | [],_ => []
  | m::ms,x => slot m (phase x)++timed ms (x/5)

theorem length (ms : List Nat) (x : Nat) : (timed ms x).length=29*ms.length+2*ms.sum := by
  induction ms generalizing x with
  | nil => rfl
  | cons m ms ih =>
    rw [timed,List.length_append,slot,List.length_append,List.length_replicate,
        (show ∀d,(code d).length=29 by decide),ih,List.length_cons,List.sum_cons]
    omega

theorem add (ms : List Nat) (x n : Nat) (b : x<5^ms.length) :
    Sends (timed ms x) (rep cell n) (timed ms (x+n))
      (rep cell ((x+n)/5^ms.length)) := by
  induction ms generalizing x n with
  | nil =>
    change x<1 at b
    rw [show x=0 by omega,Nat.zero_add,List.length_nil,Nat.pow_zero,Nat.div_one]
    exact ⟨rfl,rfl⟩
  | cons m ms ih =>
    rw [List.length_cons,Nat.pow_succ'] at b
    have a := digit m (phase x) n
    have q := ih (x/5) (((phase x).val+n)/5) ((Nat.div_lt_iff_lt_mul (by decide)).mpr
      (by rw [Nat.mul_comm];exact b))
    have e : phase ((phase x).val+n)=phase (x+n) := Fin.ext (Nat.mod_add_mod x 5 n)
    have t : x/5+((phase x).val+n)/5=(x+n)/5 := by
      change x/5+(x%5+n)/5=_;omega
    have r := a.thenRun q
    rw [e,t,Nat.div_div_eq_div_mul,←Nat.pow_succ'] at r
    exact r

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Odometer.Pair
