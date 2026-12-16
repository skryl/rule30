import Rule30.CopperUnisonSetup

/-! The rendezvous lies strictly before the next real launch on either board. First reception on the active branch is during the genuine third high. -/
namespace Rule30.Copper.Unison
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
open Chant (program seedTape)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

variable (P : Word) (n : Nat)
def coef (b : Bool) (j : Nat) := 2^j*(2*body (now P b (K n+j)).tape+5)
def scheduled (b : Bool) (j : Nat) := span n*coef P n b j-age 0 (tape b)

theorem known (b : Bool) (j : Nat) :
    (rig P n).strobe (tape b) (K n+j)=scheduled P n b j := by
  change age (K n+j) (now P b (K n+j)).tape-age 0 (tape b)=_
  rw [age,Nat.pow_add,Nat.mul_assoc]
  rfl

set_option maxHeartbeats 3600000 in
private theorem safe :
    ∀i : Fin 38,(spec true i.val).tape.head?=some true →
      (spec true i.val).phase.val≠5 := by decide +kernel

theorem finite (j : Nat) (h : 26+j≤38) :
    now P true (K n+j)=Chant.lift P (spec true (26+j)) := by
  have c (k : Nat) (g : k≤38) : now P true k=Chant.lift P (spec true k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have z := ih (by omega)
      unfold spec now state at z ⊢
      rw [plus,plus _ k 1]
      exact (congrArg CTS.next z).trans (Chant.stableStep P _ (safe ⟨k,g⟩))
  have a := begins P
  unfold now state at a
  rw [highAt,←c _ h,now,state,show 26+j=16+(10+j) by omega,plus _ 16 (10+j),a]

theorem resetTime (q : Socket) (w : Nat) :
    ({q with elapsed:=w} : Socket).elapsed=w := rfl

theorem duration : (rig P n).elapsed=delay P n := resetTime (host P n 0) (delay P n)

theorem bright (q : Socket) : 0<q.period := Nat.two_pow_pos _

theorem stats :
    body (spec false 27).tape=2079 ∧ body (spec true 27).tape=131583 ∧
    body (spec true 36).tape=256 ∧ body (spec true 37).tape=532479 := by decide +kernel

theorem lifted (s : CTS.Config (program [])) :
    body (Chant.lift P s).tape=body s.tape := rfl

theorem lowOnly : body (now P false (K n+1)).tape=2079 := by
  rw [shadow]
  have a := same P false 27 (by decide)
  rw [show 26+1=27 by decide,a,lifted]
  exact stats.1

theorem highOnly : body (now P true (K n+1)).tape=131583 := by
  rw [finite _ _ _ (by decide),lifted]
  exact stats.2.1

theorem width (b : Bool) :
    scheduled P n b 1=if b then span n*526342-45 else span n*8326-13 := by
  cases b
  · rw [if_neg (by decide : ¬ false=true),scheduled,coef,lowOnly,
      show age 0 (tape false)=13 from rfl,
      show 2^1*(2*2079+5)=8326 by decide]
  rw [if_pos rfl,scheduled,coef,highOnly,
    show age 0 (tape true)=45 from rfl,
    show 2^1*(2*131583+5)=526342 by decide]

theorem third : scheduled P n true 10=span n*529408-45 := by
  rw [scheduled,coef,finite _ _ _ (by decide)]
  rw [lifted,show 26+10=36 by decide,stats.2.2.1] <;> rfl

theorem fourth : scheduled P n true 11=span n*2181044224-45 := by
  rw [scheduled,coef,finite _ _ _ (by decide)]
  rw [lifted,show 26+11=37 by decide,stats.2.2.2] <;> rfl

theorem bounds :
    8323*span n-13≤delay P n ∧ delay P n<8325*span n-13 := by
  obtain ⟨a,b,_⟩ := setting P n
  rw [Nat.pow_succ,←show span n=2^K n from rfl] at b
  unfold beginAt first at a b
  simp only [Bool.false_eq_true,if_false] at a b
  have l := large n
  omega

theorem inside (b : Bool) :
    let q := rig P n
    q.time (tape b) (K n)≤q.tick ∧ q.tick<q.time (tape b) (K n+1) := by
  have h : (rig P n).strobe (tape b) (K n)=first n b := strobe P n (delay P n) b
  have z := duration P n
  obtain ⟨a,c⟩ := bounds P n
  have l := large n
  dsimp only
  rw [Socket.time,Socket.time,h,known,width,Socket.tick,z]
  have p : 0<(rig P n).period := bright _
  refine ⟨Nat.mul_le_mul_left _ ?_,Nat.mul_lt_mul_of_pos_left ?_ p⟩
  · cases b <;> simp only [first,if_true,Bool.false_eq_true,if_false] <;> omega
  cases b <;> simp only [if_true,Bool.false_eq_true,if_false] <;> omega

theorem window :
    let q := rig P n
    q.time (tape true) (K n+10)<Chant.due q ∧
    Chant.due q<q.time (tape true) (K n+11) := by
  let p := (rig P n).period
  have e : 0<p := bright _
  have l := large n
  obtain ⟨r,s⟩ := bounds P n
  have a : span n*529408-45<259*delay P n := by omega
  have b : 259*delay P n+332≤span n*2181044224-45 := by omega
  have f := Nat.mul_lt_mul_of_pos_left a e
  have g := Nat.mul_le_mul_left p b
  rw [Nat.mul_add p, Nat.mul_left_comm p 259] at g
  rw [Nat.mul_left_comm p 259] at f
  dsimp only
  rw [Socket.time,Socket.time,known,known,third,fourth,Chant.due,Chant.links,Socket.tick,
    duration P n]
  unfold p at *
  omega

end Rule30.Copper.Unison
