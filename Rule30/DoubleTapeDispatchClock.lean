import Rule30.DoubleTapeDispatchQuick

/-! A shorter digit and register stage. Either selected carry is
ready at tick 1211. Its site determines where to begin each leg of
the stationary return. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Ring
open Ruler Loop
open Rule30.Plan.Packed (ones_bit ones)
open Routing.Op (LeftEq Pins)
open Two.Feedback.Five
set_option Elab.async false

def body (c : Bool) (target : Row) :=
  pad 83 (debit c (pad 63 (release c false target)))
def formed (x : Row) := later (due (later x 83)) 63
def before (x : Row) (c : Bool) := Guarded.after (formed x) (Loop.ticks c) (Loop.width c)
def modified (x : Row) (c : Bool) :=
  Guarded.after (swapped (formed x) c) (Loop.ticks c-35) (Loop.width c)
def center (c : Bool) : Int := if c then 923 else 936
def zbit (x : Row) (c : Bool) := run x 1211 (-center c)
def low (x : Row) := due (later x 83) 0
def count (x : Row) := (low x).toNat+2*(x 0).toNat
def written (x : Row) := second (frame (frame (formed x) 7) 8) (-16)
def Gate (x : Row) (c : Bool) :=
  Paid (later x 83) c (x 0) ∧ Transfer (formed x) c (x 0 ^^ c)

variable {x y : Row} {c : Bool} {k : Nat}

theorem ready (a : LeftEq x (pad 83 y)) (g : x 1=true) :
    LeftEq (later x 83) y ∧ ∃ p, Fits (later x 83) 0 305 (packet (x 0) p) := by
  obtain ⟨r,z,t,high,same⟩ := pad.shadow a g
  obtain ⟨p,f⟩ := Quick.fill t
  refine ⟨r,p,?_⟩
  intro i hi
  rw [Int.zero_add,same _ (by omega),←high 0 (by decide)]
  exact f i hi

theorem formed.time (x : Row) : formed x=Guarded.after x 1176 2352 := by
  rw [formed,due,later,later,Guarded.after_after,Guarded.after_after]

theorem body.pins (c : Bool) (e : Pins x k y) :
    Pins (body c x) (2352+Loop.width c+k) (body c y) := by
  have u := pad.pins 83 (load.pins (instruction c) 8 16 (by decide)
    (pad.pins 63 (release.pins c false e)))
  rw [show 16*83+(16+(16*63+(Loop.width c+k)))=2352+Loop.width c+k by omega] at u
  exact u

private theorem table (c q p : Bool) :
    steps (Loop.write c q p) 63 &&& ones 305=packet c (q ^^ c) := by
  decide +revert +kernel

theorem body.send (a : LeftEq x (body c y)) (g : x 1=true) :
    Gate x c ∧ Reached (before x c) y (x 0 ^^ c) ∧
    Reached (modified x c) y (!(x 0 ^^ c)) := by
  obtain ⟨l,p,m⟩ := ready a g
  obtain ⟨d,u,f⟩ := debit.run l m
  obtain ⟨r,v⟩ := pad.run u d.2.2.2.2.2 f
  have s : Fits (formed x) 0 305 (packet c (x 0 ^^ c)) := by
    intro i hi
    rw [←table c (x 0) p,Nat.testBit_and,ones_bit,decide_eq_true hi,Bool.and_true]
    exact v i hi
  obtain ⟨tr,b,e⟩ := release.send r s
  rw [Bool.xor_false] at b e
  exact ⟨⟨d,tr⟩,b,e⟩

theorem aligned (c : Bool) : address 0 c-1141= -center c := by cases c <;> decide

theorem contact (x : Row) :
    frame (formed x) 35=shift (run x 1211) (-1141) := by
  funext i
  rw [formed.time,Guarded.after,move,shift,←Ruler.add,frame,shift,
    show 1176+35=1211 by decide,show i+ -↑(2352:Nat)+↑(1211:Nat)=i+ -1141 by omega]

theorem Gate.value (h : Gate x c) :
    low x=c ∧ zbit x c=(!(x 0 ^^ c)) ∧ written x=(x 0 && c) := by
  have w := h.2.2.1
  rw [wire,raw,←Ruler.add,show 7+28=35 by decide,contact,shift,
    show address 0 c+ -1141= -center c by rw [←aligned];omega] at w
  refine ⟨h.1.2.2.2.2.1,(Bool.not_not _).symm.trans (congrArg Bool.not w),?_⟩
  have v := h.2.1.1.2.2.2.2.2.1
  rw [written,show (-16:Int)=0-16 by omega,v,rightBit]
  cases c <;> cases x 0 <;> decide

theorem contact.edit (x : Row) (c : Bool) :
    swapped (formed x) c=shift (flip (run x 1211) (-center c)) (-1141) := by
  funext i
  rw [swapped,toggle,wire,raw,←Ruler.add,show 7+28=35 by decide,contact]
  simp only [shift,flip,Direction.Cascade.force]
  have e := aligned c
  split <;> split
  · congr 2
  · omega
  · omega
  rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Ring
