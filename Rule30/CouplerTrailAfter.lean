import Rule30.CouplerTrailWrites

/-! On every halting input the empty launch precedes the lamp's
arrival by a factor of at least 2048. The spacers remain additive
in each of the two input bits. -/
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
set_option maxHeartbeats 130000
set_option exponentiation.threshold 512
set_option maxRecDepth 10000
set_option Elab.async false

open Bobbin (q tape stamp moment)
open Terminal (socket ray pin Landing echoAt)
open ForwardLoom.Bobbin (blank offset tip)
open ForwardLoom.Bobbin.Fifo (scan children sweep birth printedAt)
open HiddenTile.Ivy.Fifo (table tick)
local notation "cursor" => ForwardLoom.Bobbin.Fifo.phase

def exhaust (n : Nat) (a : Bool) := 270*n+82+15*a.toNat

variable (w : Word) (a b : Bool) (r : Nat)

theorem afterScale : 2048*2^(3*exhaust w.length a)≤total w.length a b r := by
  have h : 2^(30*w.length+100)≤weight w.length a b r := by unfold weight;omega
  apply Nat.le_trans _ (Nat.mul_le_mul_left (2^(rankAt w.length+1)) h)
  rw [show 2048=2^11 by decide,←Nat.pow_add,←Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold exhaust rankAt date
  cases a <;> simp [Bool.toNat] <;> omega

theorem status (g : expires w a b) :
    live source (input w a b) (exhaust w.length a) ∧
    atStep w a b (exhaust w.length a)=[] := by
  exact ⟨fun i l e => Nat.not_lt_of_ge ((exact a b w i).mp e).2 l,
    (exact a b w _).mpr ⟨(answer a b w).mp g,Nat.le_refl _⟩⟩

theorem afterEmpty (g : expires w a b) :
    2048*moment (records w a b) (exhaust w.length a)<length (depth w a b r) := by
  obtain ⟨h,v⟩ := status w a b g
  have e : launch 0 (input w a b)+elapsed source (input w a b) (exhaust w.length a)=
      launch (3*exhaust w.length a) (atStep w a b (exhaust w.length a)) :=
    (Focus.Path.reaches h).2
  rw [v,vacant] at e
  have l := afterScale w a b r
  have z := (Queue.range 0 (input w a b)).1
  rw [Bobbin.moment,(timings w a b r).2,Nat.mul_left_comm 2048]
  apply Nat.mul_lt_mul_of_pos_left _ Bobbin.positive
  change 2048*elapsed source (input w a b) (exhaust w.length a)<duration w a b r
  rw [duration]
  omega

theorem balance : launch 0 (input w false false)+launch 0 (input w true true)=
    launch 0 (input w false true)+launch 0 (input w true false) := by
  have f : body (input w false false)+body (input w true true)=
      body (input w false true)+body (input w true false) := by
    induction w with
    | nil => decide +kernel
    | cons c w ih =>
      rw [rawAge,rawAge,rawAge,rawAge,Nat.add_add_add_comm,Nat.add_add_add_comm
        (body (raw c)) (_*body (input w false true)) (body (raw c)),
        ←Nat.mul_add,←Nat.mul_add,ih]
  simp only [formula,Nat.pow_zero,Nat.one_mul]
  omega

theorem additive : depth w false false r+depth w true true r=
    depth w false true r+depth w true false r := by
  have u : weight w.length false false r+weight w.length true true r=
      weight w.length false true r+weight w.length true false r := by
    simp [weight,Bool.toNat]
    omega
  have t := congrArg (fun n => 2^(rankAt w.length+1)*n) u
  dsimp only at t
  rw [Nat.mul_add,Nat.mul_add _ (weight _ false true _)] at t
  change total w.length false false r+total w.length true true r=
      total w.length false true r+total w.length true false r at t
  have h (x y : Bool) : launch 0 (input w x y)+duration w x y r=total w.length x y r :=
    (echo w x y r).trans (actualAge w x y r).symm
  have y : duration w false false r+duration w true true r=
      duration w false true r+duration w true false r := by
    rw [←h false false,←h true true,←h false true,←h true false] at t
    have l := balance w
    omega
  have e := congrArg (fun z => q.P*z) y
  dsimp only at e
  rw [Nat.mul_add,Nat.mul_add _ (duration _ false true _),
      ←(timings w false false r).2,←(timings w true true r).2,
      ←(timings w false true r).2,←(timings w true false r).2] at e
  unfold length at e
  omega

end Rule30.Coupler.Corridor.Trail
