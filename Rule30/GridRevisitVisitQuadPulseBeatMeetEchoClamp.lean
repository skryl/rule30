import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoKeep

/-!
At a live Q report, replacing just the high cell with zero forces a particular five-trit continuation. The check below covers all ten raw bits of the causal cone.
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

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Clamp
open Ruler (frame)
open Three (western)

private def history5 (a0 b0 c0 d0 e0 f0 g0 h0 i0 j0 : Bool) : Trace :=
  let a1 := a0 ^^ (b0 || c0)
  let b1 := b0 ^^ (c0 || d0)
  let c1 := c0 ^^ (d0 || e0)
  let d1 := d0 ^^ (e0 || f0)
  let e1 := e0 ^^ (f0 || g0)
  let f1 := f0 ^^ (g0 || h0)
  let g1 := g0 ^^ (h0 || i0)
  let h1 := h0 ^^ (i0 || j0)
  let a2 := a1 ^^ (b1 || c1)
  let b2 := b1 ^^ (c1 || d1)
  let c2 := c1 ^^ (d1 || e1)
  let d2 := d1 ^^ (e1 || f1)
  let e2 := e1 ^^ (f1 || g1)
  let f2 := f1 ^^ (g1 || h1)
  let a3 := a2 ^^ (b2 || c2)
  let b3 := b2 ^^ (c2 || d2)
  let c3 := c2 ^^ (d2 || e2)
  let d3 := d2 ^^ (e2 || f2)
  let a4 := a3 ^^ (b3 || c3)
  let b4 := b3 ^^ (c3 || d3)
  [Growth.triple b0 a0,Growth.triple b1 a1,Growth.triple b2 a2,Growth.triple b3 a3,Growth.triple b4 a4]

private theorem check : ∀a b c d e f g h i j : Bool,
    history5 a b c d e f g h i j=digits "12201" →
    history5 a false c d e f g h i j=digits "02020" := by
  decide +kernel

private theorem cone (x : Row) (w : Nat) :
    history5 (x (1-↑w+0)) (x (1-↑w+1)) (x (1-↑w+2)) (x (1-↑w+3)) (x (1-↑w+4)) (x (1-↑w+5)) (x (1-↑w+6)) (x (1-↑w+7)) (x (1-↑w+8)) (x (1-↑w+9))=
      [trit x w 0,trit x w 1,trit x w 2,trit x w 3,trit x w 4] := by
  simp only [trit,show (2-↑w:Int)=(1-↑w)+1 by omega,
    Three.drift x 3,Three.drift x 2,Three.drift x 1,Three.drift x 0,
    Ruler.origin,Int.add_assoc,Int.reduceAdd,Int.add_zero]
  rfl

theorem dropGate {x : Row} {w : Nat} (e : 2≤w) (h : Shows x w (digits "12201")) :
    Shows (force x (w-2) false) w (digits "02020") := by
  let y := force x (w-2) false
  have a : [trit y w 0,trit y w 1,trit y w 2,trit y w 3,trit y w 4]=digits "02020" := by
    rw [←cone]
    simp only [y,force,show (1-↑w+1:Int)= -↑(w-2:Nat) by omega,if_true,
      if_neg (show (1-↑w+0:Int)≠ -↑(w-2:Nat) by omega),
      if_neg (show (1-↑w+2:Int)≠ -↑(w-2:Nat) by omega),
      if_neg (show (1-↑w+3:Int)≠ -↑(w-2:Nat) by omega),
      if_neg (show (1-↑w+4:Int)≠ -↑(w-2:Nat) by omega),
      if_neg (show (1-↑w+5:Int)≠ -↑(w-2:Nat) by omega),
      if_neg (show (1-↑w+6:Int)≠ -↑(w-2:Nat) by omega),
      if_neg (show (1-↑w+7:Int)≠ -↑(w-2:Nat) by omega),
      if_neg (show (1-↑w+8:Int)≠ -↑(w-2:Nat) by omega),
      if_neg (show (1-↑w+9:Int)≠ -↑(w-2:Nat) by omega)]
    apply check _ (x (1-↑w+1)) _ _ _ _ _ _ _ _
    rw [cone,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide)]
    rfl
  intro t l
  have b := congrArg (fun u : Trace => u[t]?) a
  have q : t<5 := l
  have t' : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 := by omega
  rcases t' with rfl|rfl|rfl|rfl|rfl <;> exact Option.some.inj b

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Clamp

end Rule30.Grid.Revisit.Visit
