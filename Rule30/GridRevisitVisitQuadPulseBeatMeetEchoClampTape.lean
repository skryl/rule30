import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoClampRoute

/-!
From an arbitrary length pulse train under the original program, a low intervention yields exactly four pulses at the next cut. The following unbounded program is returned unchanged.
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
open Three (western)
open Ruler (frame)
open Twin.Stage

variable {x y s : Tape} {n : Nat}

theorem release (d e : Nat) (s : Tape) : fillTrace (stack e) (reserve (d+e) s)=reserve d s := by
  have join (u v : Trace) (s : Tape) :
      Repeat.unscan (u++v) s=Repeat.unscan v (Repeat.unscan u s) := by
    induction u generalizing s with
    | nil => rfl
    | cons p u ih => rw [List.cons_append,Repeat.unscan,Repeat.unscan,ih]
  rw [reserve,reserve,stack,stack,stack,append_train,join,Repeat.packed]

theorem splice (hn : 2≤n) (h : Future x n lead) (d : drop x n=load s)
    (a : Future y n stopped) (b : drop y n=drop (steps x 4) n) :
    Future (steps y 8) (n+20) resume ∧
    drop (steps y 8) (n+20)=prefixTape body (reserve 15 s) := by
  obtain ⟨w,k⟩ := prepare hn h d
  have g : Window y n 20 front := fun i l => (congrFun b i).trans (w i l)
  obtain ⟨t,f⟩ := contact hn g a
  have eq : drop y (n+20)=drop (steps x 4) (n+20) := by rw [Rec.split,b,←Rec.split]
  refine ⟨f,?_⟩
  rw [Repeat.before,t,eq,k,←fill_append,show left.reverse++lead.reverse=stack 1 by rfl,
    shiftStock,show 16=15+1 by rfl,release]

theorem reset (hn : 2≤n) (a : Future x n resume) (d : drop x n=prefixTape body (reserve 15 s)) :
    Future (steps x 180) (n+334) ((stack 4).reverse++fence) ∧
    drop (steps x 180) (n+334)=s := by
  obtain ⟨g,k⟩ := packet route_ok hn ⟨a⟩ d
  rw [span] at g k
  rw [show 19=15+4 by rfl] at g k
  obtain ⟨u,p⟩ := g.split
  refine ⟨p.future.join ?_,?_⟩
  · rw [List.length_reverse,stack,Field.train_size,←steps_add,←Nat.mul_add]
    exact k.future
  have e : drop x (n+334)=reserve 15 s := Field.endStock d
  rw [Repeat.before,show trace (steps x 180) (n+334) 180=stack 15 from u,e,reserve,Repeat.packed]

theorem changed (hn : 2≤n) (h : Future x n lead) (d : drop x n=load s)
    (a : Future y n stopped) (b : drop y n=drop (steps x 4) n) :
    Future (steps y 188) (n+354) ((stack 4).reverse++fence) ∧ drop (steps y 188) (n+354)=s := by
  obtain ⟨g,k⟩ := splice hn h d a b
  rw [show 188=8+180 by rfl,steps_add,show n+354=n+20+334 by omega]
  exact reset (by omega) g k

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Clamp

end Rule30.Grid.Revisit.Visit
