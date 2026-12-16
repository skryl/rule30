import Rule30.CopperVerseCalibrate

/-! One fixed layout for each unordered pair of counter values. Its contact time comes from a capacity bound, both input ages and a raw empty-clock calibration. The orientation is supplied only by the chosen compiled tape. -/
namespace Rule30.Copper.Verse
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

def number (a b : Nat) (v : Bool) := age 0 (tape a b v)
def host (a b t : Nat) : Socket := ⟨machine,chosen a b,t,0⟩
def early (a b : Nat) := decide (number a b true<number a b false)
def difference (a b : Nat) := number a b (!early a b)-number a b (early a b)
def cap (a b j : Nat) :=
  max (number a b false).log2 (number a b true).log2+j*((host a b 0).width-1)
def reserve (a b : Nat) := 2^(chosen a b+(cap a b (chosen a b)+3))
def delay (a b : Nat) :=
  appointment (host a b 0) (tape a b (early a b)) (early a b) (difference a b) (reserve a b)
def rig (a b : Nat) := host a b (delay a b)
def row (a b : Nat) (v : Bool) := Chant.board (rig a b) (tape a b v)
def code (a b : Nat) := Chant.encoding (rig a b)

theorem bound (u : Word) {n : Nat} (h : u.length≤n) : 2*body u+5<2^(n+3) := by
  have v := Nat.le_trans (Queue.Binary.bounds u).2 (Nat.pow_le_pow_right (by decide : 0<2)
    (show u.length+1≤n+1 by omega))
  rw [show n+3=n+1+2 by omega,Nat.pow_add,show 2^2=4 by decide]
  omega

variable {a b : Nat} (h : a<b) (v : Bool)
include h in
theorem small : number a b v≤2^chosen a b := by
  rw [number,age,Nat.pow_zero,Nat.one_mul]
  exact Nat.le_trans (Nat.le_of_lt (bound _ (Nat.le_refl _)))
    (Nat.pow_le_pow_right (by decide) (past h v))

include h in
theorem order : number a b (early a b)<number a b (!early a b) := by
  have g : number a b false≠number a b true := by
    intro e
    apply Track.Mirror.different h
    simp only [number,age,Nat.pow_zero,Nat.one_mul] at e
    exact Queue.Binary.injective (tape a b false) (tape a b true) (by omega)
  unfold early
  by_cases p : number a b true<number a b false
  · rw [decide_eq_true p];exact p
  rw [decide_eq_false p,Bool.not_false];omega

theorem sameClock (a b m : Nat) (u : Word) :
    Unison.measure (host a b m) u=Unison.measure (host a b 0) u := by
  funext k
  unfold Unison.measure Socket.entry Socket.ray Socket.bias
  rw [show (host a b m).clock=(host a b 0).clock from rfl,
    show (host a b m).command=(host a b 0).command from rfl]

include h in
theorem setting : reserve a b≤delay a b ∧
    Unison.measure (rig a b) (tape a b v) (delay a b)=v := by
  have p := order h
  have l : difference a b≤2^((host a b 0).command+1) := by
    have e := small h (!early a b)
    change _≤2^(chosen a b+1)
    rw [Nat.pow_succ];unfold difference;omega
  obtain ⟨g,x,y⟩ := calibration (host a b 0) (tape a b (early a b)) (tape a b (!early a b))
    (early a b) (difference a b) (reserve a b) (by unfold difference;omega) l
    (Nat.add_sub_of_le (Nat.le_of_lt p)).symm
  refine ⟨g,?_⟩
  rw [rig,sameClock]
  by_cases u : v=early a b
  · rw [u];exact x
  rw [Bool.eq_not_of_ne u]
  exact y

theorem installed (a b : Nat) (v : Bool) : (code a b).row (tape a b v)=row a b v :=
  Chant.installed _ _

include h in
theorem contact :
    run (row a b v) (rig a b).tick (Chant.port (rig a b))=v := by
  rw [row,Unison.readPort]
  exact (setting h v).2

end Rule30.Copper.Verse
