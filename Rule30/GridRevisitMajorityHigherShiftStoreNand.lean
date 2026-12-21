import Rule30.GridRevisitMajorityHigherShiftStoreBridge

/-!
Both protected cells execute a NAND with a fresh arbitrary
continuation at the higher address. The first 106 incoming pairs
leave AND at the higher address and reset everything lower.
The resulting common 88 cells supply the negation.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan
open Diagonal (Digit Tape)
open Diagonal.Packets (readAt)
open LampStop.Borrow (Reads)
open LampStop.Borrow.Plate (cell Band)
open Word (Line)
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
set_option Elab.async false

def state (g u : Bool) : Data := ⟨90,slice g u⟩
def drive := Register.pulses
  "0001203331133110120320202230302103223021210331013023210233213300103122331203033003222333232101130132210302"
def common : Nat := 0xfc3399ed60b0d5ce87b0cf
def after (b : Bool) := common ||| (b.toNat <<< 89)
def plate : Nat := 0xf30de173ab0d06b799cc3f
def exit := LampStop.Borrow.Plate.word 44 plate
def load (f : Tape) := prepend drive (across exit f)

theorem driving : drive.length=106 := by decide +kernel
theorem time : exit.length=44 := by decide +kernel
theorem reset : ∀g u : Bool,90≤(feed (state g u) drive).width ∧
    ((feed (state g u) drive).bits &&& mask)=after (g && u) := by decide +kernel
theorem layout : ∀(b : Bool) (i : Fin 88),
    (after b).testBit (87-i.val)=plate.testBit i.val := by decide +kernel
theorem endPair : ∀b : Bool,
    ((after b).testBit 88,(after b).testBit 89)=(false,b) := by decide +kernel
theorem negate : ∀b : Bool,
    LampStop.Borrow.finish (false,b) exit=(false,!b) := by decide +kernel

variable {x : Row} {p : Int} {g u b : Bool} {f : Tape} {s : Data} {a : Nat}

theorem trim (h : Loaded x p s) (l : 90≤s.width) (e : s.bits &&& mask=a) :
    Loaded x p ⟨90,a⟩ := by
  intro i d
  change i<90 at d
  change x (p+↑i)=a.testBit i
  have f : mask.testBit i=true := by
    rw [mask,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
    simp [d]
  rw [h _ (by omega),←e,Nat.testBit_and,f,Bool.and_true]

theorem proceed (h : Loaded x p ⟨90,after b⟩) (e : readAt x (p-1)=across exit f) :
    Line (run x 44) (p+44) (false,!b) f := by
  have a : Band x (p+88) 44 plate := by
    intro i l
    rw [LampStop.Borrow.Plate.cell,show p+88-1-↑i=p+↑(87-i:Nat) by omega,h _ (by dsimp;omega)]
    exact layout b ⟨i,l⟩
  have c := a.read
  have r : Reads x (p+2*↑exit.length-1) 0 exit := by
    rw [time,show (2:Int)*↑(44:Nat)=88 by decide]
    exact c
  have q := hand r e
  rw [time,show (2:Int)*↑(44:Nat)=88 by decide] at q
  have d : (x (p+88),x (p+88+1))=(false,b) := by
    have a := h 88 (by dsimp;decide)
    have c := h 89 (by dsimp;decide)
    rw [show p+88=p+↑(88:Nat) by omega,show p+↑(88:Nat)+1=p+↑(89:Nat) by omega,a,c]
    exact endPair b
  have y := q.pass d
  rw [time,negate,show p+88-↑(44:Nat)=p+44 by omega] at y
  exact y

theorem collect (h : Loaded x p (state g u)) (e : readAt x (p-1)=load f) :
    Loaded (run x 106) (p-106) ⟨90,after (g && u)⟩ ∧
      readAt (run x 106) (p-106-1)=across exit f := by
  have a : Supply x p drive (across exit f) := e
  have d := trim (evolve h a.first) (reset g u).1 (reset g u).2
  have c := a.later
  rw [driving,show (↑(106:Nat):Int)=106 by rfl] at d c
  exact ⟨d,c⟩

theorem nand (h : Loaded x p (state g u)) (e : readAt x (p-1)=load f) :
    Line (run x 150) (p-62) (false,!(g && u)) f := by
  obtain ⟨a,c⟩ := collect h e
  have z := proceed a c
  rw [←run_add,show p-106+44=p-62 by omega] at z
  exact z

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan
