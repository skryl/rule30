import Rule30.BobbinRelayRailTwentyThreeParallelFieldProgram

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Arithmetic and comparisons compose at every legal prefix, without
a fresh input pin at any transition. Instructions and their times
are fixed in advance. The counter and the decisions are computed
on one orbit.
-/

namespace Field.Machine
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

def input (f : Program) (c : Bool) := Rec.concat (Field.head c).testBit 16 (code f 0)

def states (f : Program) (c : Bool) : Nat → Registers
  | 0 => ⟨c,0⟩
  | j+1 => (f j).change (states f c j)

def time (f : Program) : Nat → Nat
  | 0 => 0
  | j+1 => time f j + (f j).ticks

def ray (f : Program) : Nat → Nat
  | 0 => 16
  | j+1 => ray f j + (f j).size

def Valid (f : Program) (c : Bool) (k : Nat) := ∀j<k,(f j).permit (states f c j)

def sample (x : Row) (t n : Nat) := Rule30.run x t (↑t-↑n)

variable (f : Program) (c : Bool)

theorem launch :
    Running (input f c) 16 0 c ∧ drop (input f c) 16=code f 0 := by
  have t : Window (input f c) 0 (14+2) (Field.head c).testBit := by
    intro i l
    rw [Nat.zero_add]
    exact if_pos l
  refine ⟨⟨rfl,⟨Live.fits_ok t ?_⟩⟩,Rec.tail _ _ _⟩
  cases c <;> decide +kernel

theorem site (j : Int) :
    row (input f c) j=(if j= -9 then c else row (input f false) j) := by
  have g (i : Fin 16) (v : Bool) :
      (if i.val=9 then v else (Field.head false).testBit i.val)=(Field.head v).testBit i.val := by
    decide +revert +kernel
  have e : RingScan.replace (input f false) 9 c=input f c := by
    funext i
    rw [RingScan.replace,input,input,Rec.concat,Rec.concat]
    by_cases l : i<16
    · rw [if_pos l,if_pos l]
      exact g ⟨i,l⟩ c
    simp only [if_neg l,if_neg (by omega : i≠9)]
  have a (x : Tape) (v : Bool) :
      row (RingScan.replace x 9 v) j=(if j= -9 then v else row x j) := by
    simp only [RingScan.row,RingScan.replace]
    (repeat' split) <;> first | rfl | omega
  have t := a (input f false) c
  rw [e] at t
  exact t

theorem validRay (j : Nat) : 16≤ray f j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => rw [ray];omega

theorem position (j : Nat) (l : Valid f c j) :
    Running (steps (input f c) (time f j)) (ray f j)
        (states f c j).pulses (states f c j).data ∧
      drop (steps (input f c) (time f j)) (ray f j)=code f j := by
  induction j with
  | zero => exact launch _ _
  | succ j ih =>
    obtain ⟨h,d⟩ := ih (fun i hi => l _ (by omega))
    have g := validRay f j
    rw [time,steps_add,ray,states]
    exact Op.execute _ _ (by omega) h (d.trans (openCode _ _)) (l j (by omega))

theorem ordinary (x : Tape) (t n : Nat) : sample (row x) t n=steps x t n := by
  have g := congrFun (run_eq x t) n
  simp only [atTime,Cascade.frame,Int.zero_add] at g
  exact g

theorem data (j : Nat) (l : Valid f c j) :
    sample (row (input f c)) (time f j+(12*(states f c j).pulses+6)) (ray f j-1)=
      (states f c j).data := by
  have g := validRay f j
  have t := (position f c j l).1.mark
  rw [show ray f j=ray f j-1+1 by omega] at t
  rw [ordinary,steps_add,steps_add]
  exact stored t

theorem compare (j : Nat) (l : Valid f c j) {p : Bool} (e : f j=.compare p) :
    sample (row (input f c)) (time f j+9) (ray f j)=(!((states f c j).pulses==0)) ∧
    sample (row (input f c)) (time f j+54) (ray f j+71)=
      Select.test p ((states f c j).pulses==0) := by
  obtain ⟨h,d⟩ := position f c j l
  rw [openCode,e] at d
  have g := validRay f j
  have z := Select.branch (pol:=p) (by omega) h d
  rw [ordinary,steps_add,ordinary,steps_add,show 54=48+6 by decide,steps_add]
  exact ⟨Select.contact h d,stored (n:=ray f j+71) z.1.mark⟩

theorem digit (j : Nat) (l : Valid f c j) {a b : Bool} {m : Mode} (e : f j=.digit a b m) :
    sample (row (input f c)) (time f j+(12*(states f c j).pulses+351)) (ray f j+507)=
      sum (states f c j).data a b := by
  obtain ⟨h,d⟩ := position f c j l
  rw [openCode,e,Op.emit,beforeStep] at d
  have g := validRay f j
  have t := Repeat.before (steps (input f c) (time f j)) (ray f j) (12*(states f c j).pulses)
  rw [show trace _ _ _=_ from h.pulses,d,
    ←show stack (states f c j).pulses=Twin.train history [] (states f c j).pulses from rfl,
    shiftStock,command,pack] at t
  have u := packet
    (Works.follow (readFirst (states f c j).data a) (readSecond (states f c j).data a b))
    (by omega) h.mark t
  rw [count,(spans a b).1,(spans a b).2.1] at u
  rw [ordinary,steps_add,steps_add,show 351=348+3 by decide,steps_add]
  exact measure (n:=ray f j+507) u.2

end Field.Machine

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
