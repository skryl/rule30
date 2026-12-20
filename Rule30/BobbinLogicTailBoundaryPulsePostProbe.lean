import Rule30.BobbinLogicTailBoundaryPulsePostPair

/-! A local interface to the same detector. The last 90 rays of
an ordinary 632-ray plate contain a raw high at offset eleven.
A low here and just seven incoming pulses suffice to launch the
underflow word. The following tape can be arbitrary. -/
namespace Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Three (western)
open Ruler (frame)
open Twin.Stage
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false

namespace Probe
variable {x s : Tape} {n j : Nat}

def pattern := parse "100000"
def bits (b : Bool) := 0x3e28f8a3e28f8a3e28f83a8+2048*b.toNat
def switch (b : Bool) (s : Tape) := Rec.concat (bits b).testBit 90 s

theorem only (b : Bool) (s : Tape) (i : Nat) :
    switch b s i=if i=11 then b else switch true s i := by
  have q : ∀b : Bool,∀i : Fin 90,(bits b).testBit i.val=
      if i.val=11 then b else (bits true).testBit i.val := by decide +kernel
  by_cases e : i<90
  · rw [switch,switch,Rec.concat,Rec.concat,if_pos e,if_pos e]
    exact q b ⟨i,e⟩
  rw [switch,switch,Rec.concat,Rec.concat,if_neg e,if_neg e,if_neg (by omega)]

theorem clear (s : Tape) : switch true s=prefixTape pattern s := by
  have f : ∀i : Fin 90,(bits true).testBit i.val=prefixTape pattern empty i.val :=
    by decide +kernel
  funext i
  by_cases e : i<90
  · rw [switch,Rec.concat,if_pos e,Field.early pattern s empty _ e]
    exact f ⟨i,e⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 90≤i)
  rw [switch,Rec.concat,if_neg (by omega),Nat.add_sub_cancel_left]
  exact (Field.late pattern s i).symm

theorem pulse (hn : 2≤n) (q : Distance x n 7) (d : drop x n=switch false s) :
    Future x (n+90) ((stack 4).reverse++fence) ∧ drop x (n+90)=s := by
  obtain ⟨w,v⟩ := Stage.unpack d
  have check : examine 88 (bits false) [] (stack 7).reverse
      ((stack 4).reverse++fence)=true := by decide +kernel
  rw [past_irrelevant (by decide : 4≤(stack 7).reverse.length) _ _ _ (trace x n 4)] at check
  exact ⟨examine_ok (l:=88) hn w rfl q.future check,v⟩

theorem contact (hn : 2≤n) (p : List Bool) (q : Distance x n (7+j))
    (d : drop x n=prefixTape p (switch false s)) :
    Future x (n+Field.width p+90) ((stack 4).reverse++fence) ∧
    drop x (n+Field.width p+90)=s := by
  have y : drop (steps x (12*7)) n=prefixTape p (fillTrace (stack 7) (switch false s)) := by
    rw [Repeat.before,show trace _ _ _=_ from q.split.1,d]
    exact shiftStock _ _ _
  have f : Distance x (n+Field.width p) 7 := Field.across q.split.1 y
  exact pulse (by omega) f (endStock d)

theorem emits (p : List Bool) (s : Tape) :
    let y := prefixTape p (switch false s)
    Shows (Toggle.board y) (Field.width p+90) ((stack 4).reverse++fence) := by
  let y := prefixTape p (switch false s)
  obtain ⟨a,d⟩ := Field.Machine.Fixed.start 3 false y
  have f := a.pulses
  rw [show 3*3=7+2 by rfl] at f
  have h := contact (s:=s) (j:=2) (by omega) p f d
  have e := installed y
  exact Toggle.expose (r:=Field.width p+90) e.1 a.pulses
    (d.trans e.2.symm) (by rw [←Nat.add_assoc];exact h.1) (by omega) (by decide)

end Probe
end Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Post
