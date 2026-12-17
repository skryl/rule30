import Rule30.BobbinReachQuiet

/-! After a uniform command cutoff the whole payload and the next rank are already outside. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Reach
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

variable {x y : Row} {c : Clock} {u w : Word} {b d : Int} {i j k m n p r s t : Nat}

variable (B : Board)

def Board.limit (i : Nat) :=
  B.clock.P*B.clock.E+B.atTick+30<B.clock.P*(2^i*3)

def Board.start := B.clock.E+B.atTick+30

theorem Board.eventually (l : B.start≤i) : B.limit i := by
  have h : B.clock.E+B.atTick+30≤i := l
  have f := Nat.lt_two_pow_self (n:=i)
  have u := Nat.le_mul_of_pos_left (B.atTick+30) B.clock.positive
  have g := Nat.mul_lt_mul_of_pos_left
    (show B.clock.E+(B.atTick+30)<2^i*3 by omega) B.clock.positive
  rw [Nat.mul_add] at g
  unfold Board.limit
  omega

theorem spare (w : Word) (i : Nat) :
    2^(i+1+w.length)+2^i*3≤age i w := by
  rw [age,Nat.pow_add,Nat.pow_succ,Nat.mul_assoc,←Nat.mul_add]
  apply Nat.mul_le_mul_left
  have := (Queue.Binary.bounds w).1
  omega

theorem Board.fits (h : B.limit i) (e : B.clock.E+n=age i w)
    (l : r≤i+1+w.length) :
    B.atTick+B.clock.P*2^r+30<B.clock.P*n := by
  have a := Nat.pow_le_pow_right (by decide : 0<2) l
  have f := spare w i
  rw [←e] at f
  have g := Nat.mul_le_mul_left B.clock.P (show 2^r+2^i*3≤B.clock.E+n by omega)
  rw [Nat.mul_add,Nat.mul_add] at g
  unfold Board.limit at h
  omega

theorem Board.taps (h : B.limit i) (e : B.clock.E+n=age i w)
    (l : r≤i+1+w.length) : B.cut<B.point (B.clock.P*n) r :=
  B.outside _ _ (B.fits h e l)

theorem Board.allRanks (h : B.limit i) (e : B.clock.E+n=age i w)
    (g : ∀ j<B.point (B.clock.P*n) (i+1+w.length),
      y j=run B.initial (B.clock.P*n) j) :
    ∀ a m : Nat,¬hit (run y m) (B.atSite-41*↑a) :=
  B.clear _ _ (B.fits h e (Nat.le_refl _)) g

theorem Board.anyProgram (p : CTS.Program) (e : B.clock.E=age 0 w)
    (h : Queue.Flare.Focus.Path.live p w i) (l : B.start≤i) :
    let t := B.clock.P*Queue.Binary.elapsed p w i
    let r := i+1+(Queue.Flare.Focus.Path.state p w i).tape.length
    B.cut<B.point t r ∧
      ∀ z : Row,(∀ j<B.point t r,z j=run B.initial t j) →
      ∀ a m : Nat,¬hit (run z m) (B.atSite-41*↑a) := by
  have r := (Queue.Binary.reaches e h).2.1
  have g := B.eventually l
  exact ⟨B.taps g r (Nat.le_refl _),fun _ q => B.allRanks g r q⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Reach
