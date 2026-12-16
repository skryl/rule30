import Rule30.CopperAnthemSource

/-! Three branches enter one common 40-command cycle. The fourth settles into a 48-command two-letter fixed point. All four run forever. -/
namespace Rule30.Copper.Anthem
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
open Quartet (Grid)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Quartet (adapter mounted shift entry raw reader time moving atSite literal simulation actual strict)
set_option Elab.async false
set_option maxRecDepth 4096

def seed := Weave.start M.compile (false,[false])
def dark := Weave.start M.compile (true,[true,false])
def lit := Weave.start M.compile (true,[false])
def target (x y : Bool) := if nand x y then lit else dark

private abbrev same (v w : CTS.Config p) := v.phase=w.phase ∧ v.tape=w.tape
private theorem eqv {v w : CTS.Config p} (e : same v w) : v=w := by
  cases v;cases w;rcases e with ⟨rfl,rfl⟩;rfl

theorem forty : iterateSource CTS.next seed 40=seed := eqv (by decide +kernel)
theorem half : iterateSource CTS.next seed 20=lit := eqv (by decide +kernel)
theorem fortyEight : iterateSource CTS.next dark 48=dark := eqv (by decide +kernel)

theorem spin (v : CTS.Config p) (d : Nat) (w : iterateSource CTS.next v d=v) (i : Nat) :
    iterateSource CTS.next v (d*i)=v := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Nat.mul_succ,plus,ih,w]

private theorem marks :
    ∀i : Fin 40,(iterateSource CTS.next seed i.val).tape.head?=some true ↔
      i.val=0 ∨ i.val=10 ∨ i.val=20 ∨ i.val=34 := by decide +kernel

theorem highs (i : Nat) :
    High seed i ↔ i%40=0 ∨ i%40=10 ∨ i%40=20 ∨ i%40=34 := by
  unfold High
  conv => lhs;rw [←Nat.div_add_mod i 40,plus,spin seed 40 forty]
  exact marks ⟨i%40,by omega⟩

theorem signature (i : Nat) : Triple seed i ↔ i%40=0 := by
  rw [Triple,highs,highs,highs];omega

set_option maxHeartbeats 1800000 in
private theorem boundary : ∀x y : Bool,nand x y=true → iterateSource CTS.next (initial x y) 248=seed :=
  by
    have e : ∀x y : Bool,nand x y=true → same (iterateSource CTS.next (initial x y) 248) seed :=
      by decide +kernel
    exact fun x y h => eqv (e x y h)

theorem fixed : M.turn (true,[true,false])=(true,[true,false]) := rfl
theorem reach : iterateSource CTS.next (initial true true) 100=dark := eqv (by decide +kernel)

variable (h n : Nat) (x y : Bool)

theorem singleton (e : nand x y=true) :
    iterateSource CTS.next (root h x y) (before h+248)=seed := by
  rw [plus,preparation,boundary x y e]

theorem triple (e : nand x y=true) (j : Nat) :
    Triple (root h x y) (before h+248+j) ↔ j%40=0 := by
  rw [Triple,High,High,High,Nat.add_assoc (before h+248) j,Nat.add_assoc (before h+248) j 20,
    plus _ (before h+248) j,plus _ (before h+248) (j+10),plus _ (before h+248) (j+20),singleton _ _ _ e]
  exact signature _

theorem veto (e : nand x y=false) : x=true ∧ y=true := by
  cases x <;> cases y <;> first | contradiction | exact ⟨rfl,rfl⟩

theorem arrived : now h x y (K h n)=target x y := by
  change iterateSource CTS.next (root h x y) _=_
  by_cases a : nand x y=true
  · rw [show K h n=(before h+248)+(40*turns n+20) by unfold K turns;omega,
      plus _ (before h+248),singleton _ _ _ a,plus,spin seed 40 forty,half,target,if_pos a]
  obtain ⟨rfl,rfl⟩ := veto _ _ (Bool.eq_false_iff.mpr a)
  rw [show K h n=before h+(100+48*(6+5*n)) by unfold K;omega,
    plus _ (before h),preparation,plus,reach,spin dark 48 fortyEight]
  rfl

theorem signal : (now h x y (K h n)).tape.head?=some (nand x y) := by
  rw [arrived,target]
  cases e : nand x y <;> rfl

theorem liveAll (j : Nat) : live p (tape h x y) j := by
  intro i a b
  have d (m : Nat) : (iterateSource CTS.next (now h x y i) m).tape=[] := by
    induction m with
    | zero => exact b
    | succ m ih =>
      have e : (now h x y i).tape=[] := b
      rw [iterateSource,show CTS.next (now h x y i)=now h x y i by rw [CTS.next,e]]
      exact ih
  have z := signal h i x y
  have q : i≤K h i := by unfold K;omega
  have f : now h x y (K h i)=iterateSource CTS.next (now h x y i) (K h i-i) := by
    unfold now state
    rw [←plus,Nat.add_sub_of_le q]
  rw [f,d] at z
  contradiction

end Rule30.Copper.Anthem
