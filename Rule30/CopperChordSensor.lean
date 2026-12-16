import Rule30.CopperChordScript

/-! An isolated vertical lamp at the stationary detector repeats on one polarity. The other polarity has no isolated lamps at any time. -/
namespace Rule30.Copper.Chord
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Carillon (Stream Token)
open Ruler (frame)
open Carillon.Token
open Coda (Same)
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock)
open Flare.Focus.Path (state live)
open Binary (age elapsed)
open Diagonal.Packets.Spatial (Determined)


set_option Elab.async false

def report (x : Row) (t : Nat) :=
  ¬MovingReel.watch x t ∧ MovingReel.watch x (t+period) ∧ ¬MovingReel.watch x (t+period+period)

variable (b c : Bool) (e : Row)

theorem pattern (i : Nat) :
    atTick b c (i+1)≠hot ∧ atTick b c (i+2)=hot ∧ atTick b c (i+3)≠hot ↔
      b=true ∧ i%40+1=reset c := by
  have g : ∀x y : Bool,∀d : Fin 40,let k := d.val
      atTick x y (k+1)≠hot ∧ atTick x y (k+2)=hot ∧ atTick x y (k+3)≠hot ↔
        x=true ∧ k%40+1=reset y := by decide
  have a := g b c ⟨i%40,by omega⟩
  unfold atTick at a ⊢
  simpa only [show i%40%40=i%40 by omega,show (i%40+1)%40=(i+1)%40 by omega,
    show (i%40+2)%40=(i+2)%40 by omega,show (i%40+3)%40=(i+3)%40 by omega] using a

theorem lamp (t : Nat) :
    MovingReel.watch (start b c e) t ↔ ∃k,t=moment k ∧ atTick b c (k+1)=hot := by
  rw [start,(install.station _ _ _).sounded]
  simp only [history,Carillon.mark]

theorem slot (k : Nat) :
    MovingReel.watch (start b c e) (moment k) ↔ atTick b c (k+1)=hot := by
  rw [lamp]
  constructor
  · rintro ⟨j,u,a⟩
    rw [show k=j by unfold moment period at u;omega]
    exact a
  intro u
  exact ⟨k,rfl,u⟩

theorem atDate (i : Nat) :
    report (start b c e) (moment i) ↔ b=true ∧ i%40+1=reset c := by
  rw [report,show moment i+period=moment (i+1) by unfold moment period;omega,
    show moment (i+1)+period=moment (i+2) by unfold moment period;omega,slot,slot,slot]
  exact pattern _ _ _

def date (c : Bool) (k : Nat) := moment (40*k+(reset c-1))

theorem timing (t : Nat) : report (start b c e) t ↔ b=true ∧ ∃k,t=date c k := by
  have d : reset c=5 ∨ reset c=15 := by cases c <;> decide
  constructor
  · intro a
    obtain ⟨j,g,_⟩ := (lamp _ _ _ _).mp a.2.1
    have u : t=moment (j-1) := by unfold moment period at *;omega
    rw [u,atDate] at a
    exact ⟨a.1,(j-1)/40,by rw [u,date];congr 1;omega⟩
  rintro ⟨v,k,rfl⟩
  rw [date,atDate]
  exact ⟨v,by omega⟩

end Rule30.Copper.Chord
