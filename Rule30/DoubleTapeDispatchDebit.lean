import Rule30.DoubleTapeDispatchPad

/-! The fresh digit starts at one. After the command debits it, its
written low bit (or its complement) becomes the phase of the live
register. The old phase is immaterial. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Loop
open Ruler
open Routing.Op (LeftEq Pins)
open Rule30.Plan.Packed (ones ones_bit)
open Direction.Cascade (digit)
open Two.Feedback.Five
set_option Elab.async false

def instruction (c : Bool) := 4946+c.toNat
def debit (c : Bool) := load (instruction c) 8 16
def due (x : Row) := Guarded.after x 8 16
def Paid (x : Row) (c q : Bool) :=
  x 0=q ∧ digit x (-16)=1 ∧
  digit (due x) 0+q.toNat=1 ∧ due x 6=(!q) ∧ due x 0=c ∧ due x 1=true

def write (c q p : Bool) := evolve (instruction c ||| (packet q p <<< 16)) 8

private theorem table (c q p : Bool) :
    let u := instruction c
    let z := write c q p
    u<2^16 ∧ u.testBit 6=true ∧ u.testBit 3=false ∧
    z.testBit 6=(!q) ∧ z.testBit 3=false ∧ z.testBit 0=c ∧ z.testBit 1=true ∧
    steps z 63 &&& ones 305=packet c (q ^^ c) := by
  decide +revert +kernel

variable {x y : Row} {c q p : Bool} {k : Nat}

theorem debit.run (a : LeftEq x (debit c y)) (f : Fits x 0 305 (packet q p)) :
    Paid x c q ∧ LeftEq (due x) y ∧ Fits (due x) 0 305 (write c q p) := by
  obtain ⟨low,r⟩ := load.full a
  change Fits x (-16) 16 (instruction c) at low
  obtain ⟨s,u,v,b,d,e,h,_⟩ := table c q p
  have all := low.join (n:=305) (v:=packet q p) (by rw [show (-16:Int)+↑(16:Nat)=0 by omega];exact f) s
  have g : Fits (due x) 0 305 (write c q p) := by
    intro i hi
    rw [due,Guarded.after,shift,show (0:Int)+↑i+ -↑(16:Nat)= -16+↑i by omega]
    exact read all 8 i (by omega)
  have bit0 : x 0=q := by simpa using (f 0 (by decide)).trans (pattern q p).1
  have bit6 : due x 6=(!q) := (g 6 (by decide)).trans b
  have bit3 : due x 3=false := (g 3 (by decide)).trans d
  refine ⟨⟨bit0,?_,?_,bit6,(g 0 (by decide)).trans e,(g 1 (by decide)).trans h⟩,r,g⟩
  · change (x (-16+↑(6:Nat))).toNat+2*(x (-16+↑(3:Nat))).toNat=1
    rw [low 6 (by decide),low 3 (by decide),u,v]
    rfl
  rw [digit,Int.zero_add,Int.zero_add,bit6,bit3]
  cases q <;> decide

def prepare (c : Bool) (y : Row) := pad 608 (debit c (pad 63 y))
def issue (x : Row) := later (due (later x 608)) 63

theorem issue.time (x : Row) : issue x=Guarded.after x 5376 10752 := by
  rw [issue,due,later,later,Guarded.after_after,Guarded.after_after]

theorem prepare.pins (c : Bool) (a : Pins x k y) :
    Pins (prepare c x) (10752+k) (prepare c y) := by
  have v := pad.pins 608 (load.pins (instruction c) 8 16 (by decide) (pad.pins 63 a))
  rw [show 16*608+(16+(16*63+k))=10752+k by omega] at v
  exact v

theorem prepare.send (a : LeftEq x (prepare c y)) (g : x 1=true) :
    Paid (later x 608) c (x 0) ∧ LeftEq (issue x) y ∧
    Fits (issue x) 0 305 (packet c (x 0 ^^ c)) := by
  obtain ⟨l,p,m⟩ := pad.ready a g (by decide)
  obtain ⟨paid,o,f⟩ := debit.run l m
  obtain ⟨r,u⟩ := pad.run o paid.2.2.2.2.2 f
  refine ⟨paid,r,?_⟩
  intro i hi
  rw [←(table c (x 0) p).2.2.2.2.2.2.2,Nat.testBit_and,ones_bit,
    decide_eq_true hi,Bool.and_true]
  exact u i hi

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Loop
