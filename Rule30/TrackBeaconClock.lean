import Rule30.TrackBeaconVisit

/-! A single period-one reference for all instances. Every board is
finite, with blank exteriors. The reference is the adjacent pair 11. -/
namespace Rule30.TrackBeacon
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open DoubleRelay.Bobbin
open Ruler (frame)
set_option Elab.async false

def pair : Row := fun i => decide (i= -1 ∨ i=0)

theorem edge (t : Nat) :
    run pair t (-1-↑t)=true ∧ (∀i : Int,i< -1-↑t → run pair t i=false) := by
  induction t with
  | zero =>
    rw [run]
    exact ⟨by decide,fun i e => decide_eq_false (by omega)⟩
  | succ t ih =>
    rw [run]
    constructor
    · rw [Rule30.step,ih.2 _ (by omega),ih.2 _ (by omega),
        show -1-↑(t+1:Nat)+1= -1-↑t by omega,ih.1]
      rfl
    intro i e
    rw [Rule30.step,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
    rfl

def clock : Clock where
  x := pair
  d := 0
  P := 1
  E := 0
  B := fun j => 1+2*2^j
  H := by
    intro i e
    rw [frame,run,run,Rule30.step,show i+↑(1:Nat)-1=i by omega,
      show pair (i+↑(1:Nat))=false by exact decide_eq_false (by omega),
      show pair (i+↑(1:Nat)+1)=false by exact decide_eq_false (by omega)]
    cases pair i <;> rfl
  L := by
    intro j
    have h := Nat.two_pow_pos j
    rw [frame,Nat.one_mul,
      show 0-↑(1+2*2^j:Nat)+↑(2^j:Nat)= -1-↑(2^j:Nat) by omega,(edge _).1,
      show pair (0-↑(1+2*2^j:Nat))=false by exact decide_eq_false (by omega)]
    decide

theorem blank (P w : Word) (i : Int)
    (e : i< -1-2*↑(age clock 0 P (Weave.input w)) ∨ 0<i) :
    board clock P w i=false := by
  rcases e with e|e
  · rw [board,Clock.row,frame,show clock.P=1 by rfl,Nat.one_mul]
    exact (edge _).2 _ (by omega)
  rw [board,clock.fixed _ i (show (0:Int)≤i by omega)]
  change pair i=false
  exact decide_eq_false (by omega)

end Rule30.TrackBeacon
