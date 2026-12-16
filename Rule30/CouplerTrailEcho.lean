import Rule30.CouplerTrailAlign

/-! Every scheduled contact is an actual echo of the earlier
generated lamp, even though preparation does not compute its index. -/
namespace Rule30.Coupler.Corridor.Trail
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Queue.Flare.Focus.Path (elapsed state live)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (load printed)
open CTS (initial next halted)
set_option maxHeartbeats 200000
set_option exponentiation.threshold 512
set_option maxRecDepth 10000
set_option Elab.async false

open Bobbin (q tape stamp moment)
open Terminal (socket ray pin Landing echoAt)
open ForwardLoom.Bobbin (blank offset tip)
open ForwardLoom.Bobbin.Fifo (scan children sweep birth printedAt)
open HiddenTile.Ivy.Fifo (table tick)
local notation "cursor" => ForwardLoom.Bobbin.Fifo.phase

def copies (w : Word) (a b : Bool) (r : Nat) :=
  (2*weight w.length a b r-(body (atStep w a b (date w.length))+4))/4

variable (w : Word) (a b : Bool) (r : Nat)

theorem bound :
    body (atStep w a b (date w.length))<2^(30*w.length+87) :=
  Nat.lt_of_lt_of_le (Queue.bounded _) (Nat.pow_le_pow_right
    (by decide) (by have := size w a b;omega))

theorem scaled : 2^(30*w.length+100)=2^(30*w.length+87)*8192 := by
  rw [show 30*w.length+100=30*w.length+87+13 by omega,Nat.pow_add]

theorem count : 2^(30*w.length+97)+33*r≤copies w a b r := by
  have h := bound w a b
  rw [copies,weight,scaled,show 30*w.length+97=30*w.length+87+10 by omega,
    Nat.pow_add,show 2^10=1024 by decide]
  omega

theorem matchAt :
    2*weight w.length a b r=body (atStep w a b (date w.length))+4+4*copies w a b r := by
  have h := bound w a b
  obtain ⟨u,v,_⟩ := generated w a b
  rw [v,body] at h
  have y := Nat.two_pow_pos (30*w.length+86)
  rw [copies,weight,v,body,scaled,
    show 30*w.length+87=30*w.length+86+1 by omega,Nat.pow_succ] at *
  cases a <;> cases b <;> simp [Bool.toNat] at h ⊢ <;> omega

theorem actualAge :
    total w.length a b r=echoAt (rankAt w.length)
      (atStep w a b (date w.length)) (copies w a b r) := by
  rw [total,Nat.pow_succ,Nat.mul_assoc,matchAt,echoAt,formula,skip,
    if_neg (by decide),Nat.pow_succ,Nat.pow_add _ _ 2,show 2^2=4 by decide]
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
  omega

theorem current : launch 0 (input w a b)+elapsed source (input w a b) (date w.length)=
    launch (rankAt w.length) (atStep w a b (date w.length)) :=
  (Focus.Path.reaches (p:=source) (w:=input w a b) (k:=date w.length)
    (fun _ h => active a b w _ (by omega))).2

theorem strobe : duration w a b r=stamp (records w a b) (date w.length)+
    2^(rankAt w.length+2)*copies w a b r := by
  rw [duration,actualAge,echoAt,←current,Bobbin.stamp]
  change launch 0 (input w a b)+elapsed source (input w a b) (date w.length)+
    skip (rankAt w.length) false+_-launch 0 (input w a b)=
    elapsed source (input w a b) (date w.length)+skip (rankAt w.length) false+_
  omega

theorem echo : launch 0 (input w a b)+duration w a b r=
    echoAt (rankAt w.length) (atStep w a b (date w.length)) (copies w a b r) := by
  rw [strobe,Bobbin.stamp,←Nat.add_assoc,←Nat.add_assoc]
  exact congrArg (fun m => m+skip (rankAt w.length) false+
    2^(rankAt w.length+2)*copies w a b r) (current w a b)

theorem timings : 0<depth w a b r ∧ length (depth w a b r)=q.P*duration w a b r := by
  have h := congruent w a b r
  rw [actualAge,←echo,Nat.mul_add] at h
  have p : 0<duration w a b r := by
    have s := Queue.positive (3*date w.length) false
    rw [strobe,Bobbin.stamp];omega
  have req (y z : Nat) (i : (y+z)%33=(y+2)%33) (v : 33≤z) :
      0<z/33 ∧ 33*(z/33)+2=z := by omega
  have l : 33≤2^74*duration w a b r :=
    Nat.le_trans (by decide : 33≤2^74) (Nat.le_mul_of_pos_right _ p)
  rw [Bobbin.period,depth,length]
  exact req _ _ h l

end Rule30.Coupler.Corridor.Trail
