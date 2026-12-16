import Rule30.CouplerFitOrder

/-! A same-width collision for every padding length. All inputs
use ordinary X/Y records and one trailing zero. -/
namespace Rule30.Coupler.Corridor.Fit
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Queue.Flare.Focus.Path (elapsed state live)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (load printed)
open CTS (initial next halted)
set_option maxHeartbeats 420000
set_option exponentiation.threshold 512
set_option maxRecDepth 10000
set_option Elab.async false

open Bobbin (q tape stamp moment)
open Terminal (socket ray pin Landing echoAt)
open ForwardLoom.Bobbin (blank offset tip)
open ForwardLoom.Bobbin.Fifo (scan children sweep birth printedAt)
open HiddenTile.Ivy.Fifo (table tick)
local notation "cursor" => ForwardLoom.Bobbin.Fifo.phase
open Trail (rankAt)

open ForwardLoom.Bobbin.Fifo (turns turn drains count transduction)
def low : Word := [false,false,false,false,false]
def mid : Word := [false,true,false,false,true]
def high : Word := [true,true,false,true,true]
def pad (n : Nat) := List.replicate (5*n) false
def block (n : Nat) (v : Word) := load (pad n++v)
def Stops (u : Word) := ∃ i,line source u i=[]

private theorem later (x : ForwardLoom.Bobbin.Fifo.State) :
    drains x ↔ drains (turns x 2) := by
  have g (s : ForwardLoom.Bobbin.Fifo.State) (h : s.ones=[]) :
      (turns s 2).ones=[] := by
    cases s with
    | mk w v =>
      change v=[] at h
      subst v
      rfl
  constructor
  · rintro ⟨i,h⟩
    refine ⟨i,?_⟩
    rw [←turns.add,Nat.add_comm,turns.add]
    exact g _ h
  rintro ⟨i,h⟩
  exact ⟨2+i,by rw [turns.add];exact h⟩

theorem leading (n : Nat) (u : Word) : count 1 (pad n++u)=count 1 u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pad,Nat.mul_succ]
    exact ih

theorem sameSource (n : Nat) (v : Word) : Stops (block n v) ↔ Stops (load v) := by
  unfold Stops block
  rw [ForwardLoom.Bobbin.Fifo.halt,ForwardLoom.Bobbin.Fifo.halt,
    later,transduction,leading,←transduction,←later]

theorem lowEnds (n : Nat) : Stops (block n low) :=
  (sameSource ..).mpr ⟨56,rfl⟩

theorem highEnds (n : Nat) : Stops (block n high) :=
  (sameSource ..).mpr ⟨86,rfl⟩

theorem midLives (n : Nat) : ¬Stops (block n mid) := by
  rw [sameSource]
  have h (i : Nat) : state source (load mid) (56+5*i)=state source (load mid) 56 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,state,Focus.Path.plus]
      change iterateSource next (state source (load mid) (56+5*i)) 5=_
      rw [ih];rfl
  rintro ⟨t,g⟩
  have v := ForwardLoom.Bobbin.blank _ t (56+5*t-t) g
  rw [Nat.add_sub_of_le (by omega)] at v
  change (state source (load mid) (56+5*t)).tape=[] at v
  rw [h] at v
  exact (by decide +kernel : (state source (load mid) 56).tape≠[]) v

def age (n : Nat) (v : Word) := launch 0 (block n v)

theorem width (n : Nat) (v : Word) (h : v.length=5) : (block n v).length=25*n+26 := by
  rw [block,ForwardLoom.Bobbin.Fifo.load.length,List.length_append,pad,
    List.length_replicate,h]
  omega

theorem common (n : Nat) : age n low≤age n mid ∧ age n mid≤age n high ∧
    age n low%33=age n mid%33 ∧ age n mid%33=age n high%33 := by
  let p := (pad n).flatMap ForwardLoom.Bobbin.Logic.bit
  have e (u : Word) : age n u=body p+2^(3*p.length)*body (load u)+1 := by
    rw [age,block,load,List.flatMap_append,List.append_assoc,formula,Nat.pow_zero,
      Nat.one_mul,Queue.append];rfl
  have z : body (load low)≤body (load mid) ∧ body (load mid)≤body (load high) ∧
      body (load low)%33=body (load mid)%33 ∧ body (load mid)%33=body (load high)%33 :=
    by decide +kernel
  have f (u v : Word) (h : body (load u)%33=body (load v)%33) : age n u%33=age n v%33 := by
    rw [e,e,Nat.add_mod,Nat.add_mod (body p),Nat.mul_mod,h,
      ←Nat.mul_mod,←Nat.add_mod]
    omega
  refine ⟨?_,?_,f _ _ z.2.2.1,f _ _ z.2.2.2⟩
  · rw [e,e]
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ z.1) _) _
  rw [e,e]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ z.2.1) _) _

theorem collision (n : Nat) {j floor c s t u : Nat} (v : 3*(25*n+26)≤j)
    (a : Initial j floor c (age n low) s) (b : Initial j floor c (age n mid) t)
    (d : Initial j floor c (age n high) u) :
    age n low+s=age n mid+t ∨ age n mid+t=age n high+u := by
  obtain ⟨i,l,m,h⟩ := common n
  apply pair a b d i l m h
  have y := (Queue.range 0 (block n high)).2
  rw [Queue.limit,width n high rfl,Nat.zero_add] at y
  exact Nat.le_trans y (Nat.le_trans (Nat.pow_le_pow_right (by decide) v)
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (by decide : 0<33)) (Nat.le_add_left ..)))

end Rule30.Coupler.Corridor.Fit
