import Rule30.CopperForteDate

/-! The common high write spans both contact and delivery. The full report at site zero, including the following missed beat, occurs strictly before the next ordinary command. -/
namespace Rule30.Copper.Forte
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

theorem early (k L : Nat) (u : Word) (h : u.length=L) :
    age (k+7) u<8*unit k L := by
  have p := Nat.mul_lt_mul_of_pos_left (Verse.bound u (Nat.le_of_eq h)) (Nat.two_pow_pos (k+7))
  rw [←Nat.pow_add,←Nat.add_assoc,Nat.pow_add 2 (k+7+L) 3,Nat.mul_comm _ (2^3)] at p
  exact p

theorem long (k L : Nat) (u : Word) (h : u.length=L+11) :
    8192*unit k L≤age (k+7+1) u := by
  have r := (Queue.Binary.bounds u).1
  rw [h] at r
  have p : 2^(L+12)≤2*body u+5 := by
    rw [Nat.pow_succ 2 (L+11)];omega
  have q := Nat.mul_le_mul_left (2^(k+7+1)) p
  rw [←Nat.pow_add,show k+7+1+(L+12)=k+7+L+13 by omega,Nat.pow_add _ _ 13,Nat.mul_comm] at q
  exact q

theorem initialAge (k L : Nat) (u : Word) (h : u.length+3≤k) : age 0 u≤unit k L := by
  rw [age,Nat.pow_zero,Nat.one_mul]
  exact Nat.le_trans (Nat.le_of_lt (Verse.bound u (Nat.le_refl _)))
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem inRange (p : CTS.Program) (u : Word) (k L t : Nat) (h : u.length+3≤k)
    (e : Composing (state p u (k+7)) L) :
    Queue.Binary.elapsed p u (k+7)<moment k L t ∧
    259*moment k L t+332<Queue.Binary.elapsed p u (k+7+1) := by
  have r := early k L _ e.now
  have s := long k L _ e.next
  have v := initialAge k L u h
  have f := bounds k L t
  have b : 0<unit k L := Nat.two_pow_pos _
  rw [Queue.Binary.elapsed,Queue.Binary.elapsed,successor p u (k+7)]
  omega

theorem extra (n m t : Nat) (p : 0<n) (h : 259*t+332<m) :
    259*(n*t)+332<n*m := by
  have d := Nat.mul_lt_mul_of_pos_left h p
  rw [Nat.mul_add,Nat.mul_left_comm n 259] at d;omega

structure Inside (q : Socket) (u : Word) (L : Nat) : Prop where
  composing : Composing (state q.prog u (q.command+7)) L
  post : q.time u (q.command+7)<q.tick
  before : Chant.due q+1<q.time u (q.command+7+1)

theorem within (q : Socket) (u : Word) (L t : Nat) (a : q.elapsed=moment q.command L t)
    (h : u.length+3≤q.command) (e : Composing (state q.prog u (q.command+7)) L) :
    Inside q u L := by
  obtain ⟨g,z⟩ := inRange q.prog u q.command L t h e
  rw [←a] at g z
  refine ⟨e,Nat.mul_lt_mul_of_pos_left g (Unison.bright q),?_⟩
  have c := extra _ _ _ (Unison.bright q) z
  rw [Chant.due,Chant.links,Socket.tick,Socket.time,Socket.strobe]
  omega

theorem ordered {a b : Nat} {v : Bool} (h : Scale.Valid a b v) :
    Inside (socket a b) (Verse.tape a b v) (length a b) :=
  within (socket a b) (Verse.tape a b v) (length a b) (Scale.date a b) rfl
    (late h) (launch h)

end Rule30.Copper.Forte
