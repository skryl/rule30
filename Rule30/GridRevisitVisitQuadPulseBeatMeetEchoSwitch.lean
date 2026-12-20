import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoClampTape

/-!
A control bit and the countdown occupy independent parts of one row. A physical XOR with the zero test is present at tick 216. In the zero case the remaining western tape differs only in its first three field records.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Switch
open Twin.Stage
open Arithmetic (Agree)

def head (b : Bool) : Nat := if b then 0xf8ba9 else 0xf8ba8
def data (b : Bool) (s : Tape) :=
  Rec.concat (head b).testBit 20 (prefixTape Clamp.body (reserve 16 s))
def load (b : Bool) (s : Tape) := delay (data b s)
def body := Reset.route.drop 3
def crossed (s : Tape) : Tape :=
  Rec.concat (0x6abe2 : Nat).testBit 20
    (Rec.concat (0x2c66d : Nat).testBit 20
      (Rec.concat (0x39ac : Nat).testBit 14 (prefixTape body (reserve 16 s))))

theorem plain (s : Tape) : load false s=Keep.load s := by
  rw [Keep.roll,Reset.setup,shiftStock,show 20=16+4 by rfl,Clamp.release]
  rfl

theorem independent (s : Tape) (j : Nat) :
    data false s j≠data true s j ↔ j=0 := by
  by_cases a : j<20
  · rw [data,data,Rec.concat,Rec.concat,if_pos a,if_pos a]
    have e : ∀i : Fin 20, (head false).testBit i.val≠(head true).testBit i.val ↔ i.val=0 := by
      decide +kernel
    exact e ⟨j,a⟩
  rw [data,data,Rec.concat,Rec.concat,if_neg a,if_neg a]
  simp [show j≠0 by omega]

private theorem far (x : Tape) (u v : Trace) (e : u.length=v.length)
    (i : Nat) (l : 2*u.length≤i) : fillTrace u x i=fillTrace v x i := by
  induction u generalizing v i with
  | nil =>
    rw [List.length_nil] at e
    rw [List.eq_nil_of_length_eq_zero e.symm]
  | cons a u ih =>
    cases v with
    | nil => simp at e
    | cons b v =>
      rw [List.length_cons,List.length_cons] at e
      rw [List.length_cons] at l
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤i by omega)
      rw [Nat.add_comm 2 j,fillTrace,fillTrace,Rail.fill,Rail.fill,push,push,
        ih v (by omega) j (by omega),ih v (by omega) (j+1) (by omega),
        ih v (by omega) (j+2) (by omega)]

private def base : Nat := 0xe1354f01e7045c5aeea9a629

private theorem before (s : Tape) : Agree 96 (data true s) (fillTrace (stack 4) base.testBit) := by
  rw [Repeat.many_ok]
  have d : ∀j : Fin 96, data true empty j.val=(Repeat.manyBits (stack 4) base).testBit j.val := by
    decide +kernel
  intro j l
  refine Eq.trans ?_ (d ⟨j,l⟩)
  rw [data,data,Rec.concat,Rec.concat]
  split
  · rfl
  exact Field.early _ _ _ _ (by rw [show Field.width Clamp.body=334 by rfl];omega)

private theorem after (s : Tape) : Agree 96 (crossed s) (fillTrace first.reverse base.testBit) := by
  rw [Repeat.many_ok]
  have d : ∀j : Fin 96, crossed empty j.val=(Repeat.manyBits first.reverse base).testBit j.val := by
    decide +kernel
  intro j l
  refine Eq.trans ?_ (d ⟨j,l⟩)
  change crossed s j=crossed empty j
  simp only [crossed,Rec.concat]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  exact Field.early _ _ _ _ (by rw [show Field.width body=300 by rfl];omega)

theorem alter (s : Tape) : change (data true s)=crossed s := by
  funext i
  by_cases l : i<96
  · have t : Agree 96 (reserve 4 (data true s)) base.testBit := by
      intro j h
      have a := Zero.Cycle.undo (before s) (stack 4) j h
      rw [Repeat.unpacked] at a
      exact a
    exact (fillLocalMany t first.reverse i l).trans (after s i l).symm
  rw [change,far _ _ (stack 4) (by decide) i (by rw [show first.reverse.length=48 by rfl];omega),
    reserve,Repeat.packed]
  rw [data,crossed,Rec.concat,Rec.concat,if_neg (by omega),if_neg (by omega)]
  change Rec.concat (Field.raw true).testBit 20
    (Rec.concat (Field.raw false).testBit 14 (prefixTape body (reserve 16 s))) (i-20)=_
  rw [Rec.concat,Rec.concat,if_neg (by omega),if_neg (by omega),Rec.concat,Rec.concat,
    if_neg (by omega),if_neg (by omega)]

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Switch

end Rule30.Grid.Revisit.Visit
