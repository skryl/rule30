import Rule30.CopperQuartetSource

/-! One combination enters the singleton. All three others run forever on six-letter words of period 168, with a phase-five payload in every later pass. -/
namespace Rule30.Copper.Quartet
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
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

abbrev M := Track.Latch.machine pattern
def count (x y : Bool) := if x then (if y then 5 else 2) else (if y then 3 else 4)
def date (x y : Bool) := if x then (if y then 1052 else 364) else (if y then 532 else 440)
def pair (x y : Bool) : Weave.State := (false,small x y)
def fixed (x y : Bool) : Weave.State :=
  if x then (true,[false,true,true,false,false,false]) else
    if y then (true,[false,false,true,true,false,false]) else (false,[false])

set_option maxHeartbeats 500000 in
private theorem verify : ∀x y : Bool,
    Weave.clock M.compile (pair x y) (count x y)=date x y ∧
    M.state (pair x y) (count x y)=fixed x y ∧
    (nor x y=false → Weave.cost M.compile (fixed x y)=168 ∧
      M.turn (fixed x y)=fixed x y ∧ 2≤(fixed x y).2.length ∧
      ∀i : Fin (count x y),2≤(M.state (pair x y) i.val).2.length) :=
  by decide +kernel

variable (h : Nat) (x y : Bool)

theorem boundary : iterateSource CTS.next (root h x y) (before h+date x y)=
    Weave.start M.compile (fixed x y) := by
  have t := M.reached (pair x y) (count x y)
  rw [(verify x y).1,(verify x y).2.1] at t
  rw [plus,(preparation h x y).2]
  exact t

theorem singleton : iterateSource CTS.next (root h false false) (before h+440)=
    Track.Latch.seed pattern := boundary h false false

theorem triple (j : Nat) :
    Triple (root h false false) (before h+440+j) ↔ j%40=0 := by
  rw [Triple,High,High,High,Nat.add_assoc (before h+440) j,Nat.add_assoc (before h+440) j 20,
    plus _ (before h+440) j,plus _ (before h+440) (j+10),plus _ (before h+440) (j+20),singleton]
  exact Track.Latch.triple_iff pattern _

variable {x y}

theorem spin (a : nor x y=false) (m : Nat) :
    iterateSource CTS.next (Weave.start M.compile (fixed x y)) (168*m)=
      Weave.start M.compile (fixed x y) := by
  obtain ⟨d,e,_⟩ := (verify x y).2.2 a
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ,plus,ih,←d,Weave.step,Weave.Machine.exactly,e]

theorem widePair (a : nor x y=false) (j : Nat) :
    2≤(M.state (pair x y) j).2.length := by
  obtain ⟨_,e,l,g⟩ := (verify x y).2.2 a
  by_cases b : j<count x y
  · exact g ⟨j,b⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt b)
  clear b
  have u : M.state (fixed x y) i=fixed x y := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Weave.Machine.state,ih,e]
  rw [Weave.Machine.advance,(verify x y).2.1,u]
  exact l

theorem wide (a : nor x y=false) (j : Nat) :
    2≤(M.state (false,word h x y) j).2.length := by
  by_cases t : h≤j
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le t
    rw [Weave.Machine.advance,(preparation h x y).1]
    exact widePair a k
  apply Nat.le_of_not_gt
  intro z
  have u := Track.Latch.wide pattern (false,word h x y) j
  have l := Nat.le_trans u (Nat.mul_le_mul_left (2^j) (show
      (M.state (false,word h x y) j).2.length≤1 by omega))
  rw [Nat.mul_one] at l
  change (word h x y).length≤_ at l
  rw [length] at l
  have b := Nat.pow_le_pow_right (by decide : 0<2) (show j≤h by omega)
  have c := Nat.two_pow_pos h
  omega

theorem quiet (a : nor x y=false) (j : Nat) : ¬Triple (root h x y) j :=
  Track.Latch.quiet pattern _ (wide h a) j

end Rule30.Copper.Quartet
