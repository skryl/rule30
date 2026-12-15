import Rule30.TwoSixValveNorBlock

/-!
A parallel update of a finite bit vector. The uniform layer
description specifies, for each output, a fixed list of source
indices and a Boolean function. Out-of-range inputs refer to the
reference tap itself and thus have logical value zero.
-/
namespace Rule30.Two.Six.Valve.Nor
open Ray.Field (Board Calibrated)
open Arithmetic (Tape)

structure Layout where
  top : Nat
  size : Nat
  slot : Nat → Nat

def Layout.get (b : Layout) (j : Nat) := if j<b.size then b.slot j else 0

def Layout.Valid (b : Layout) := 0<b.top ∧ ∀ j, j<b.size → b.slot j<b.top

def Stores (s : Board) (b : Layout) (a : Nat) (x : Tape) :=
  ∀ j, bit s a 0 (b.get j)=x j

structure Layer where
  size : Nat
  fan : Nat
  wire : Nat → Nat → Nat
  logic : Nat → Tape → Bool

def clip (n : Nat) (x : Tape) : Tape := fun j => if j<n then x j else false

def Layer.update (p : Layer) (x : Tape) : Tape := clip p.size fun i =>
  p.logic i (clip p.fan fun j => x (p.wire i j))

def Layer.program (p : Layer) (b : Layout) (i : Nat) :=
  formula 0 p.fan (fun j => .tap (b.get (p.wire i j))) (fun x => p.logic i (clip p.fan x))

def Layer.next (p : Layer) (b : Layout) : Layout :=
  ⟨Block.limit b.top (p.program b) p.size,p.size,Block.slot b.top (p.program b)⟩

def Layer.Run (s : Board) (b : Layout) (p : Layer) (a t : Nat) :=
  Block.Run s 0 b.top (p.program b) a p.size t

variable {s : Board} {p : Layer} {b : Layout} {a t u j : Nat} {x : Tape}

theorem Layout.Valid.get (e : b.Valid) (j : Nat) : b.get j<b.top := by
  rw [Layout.get];split
  · exact e.2 _ (by assumption)
  exact e.1

theorem Layer.safe (p : Layer) (e : b.Valid) : Block.Safe 0 b.top (p.program b) p.size :=
  ⟨e.1,fun i _ => Nor.safe (w:=fun j => .tap (b.get (p.wire i j))) (n:=p.fan) e.1 (fun _ _ => e.get _) _,fun _ _ => rooted ..⟩

theorem Layer.valid (p : Layer) (e : b.Valid) : (p.next b).Valid :=
  ⟨Nat.lt_of_lt_of_le e.1 (Block.lower ..),fun _ l => ((p.safe e).position l).2⟩

theorem Layer.fresh (p : Layer) (e : b.Valid) (l : j<p.size) : b.top<(p.next b).get j := by
  rw [Layout.get,if_pos (show j<(p.next b).size from l)];exact ((p.safe e).position l).1

theorem Layer.run (p : Layer) (h : Calibrated s) (e : b.Valid) (a : Nat) :
    ∃ t, Run s b p a t := Block.execute h (p.safe e) a

theorem Layer.Run.unique (g : Run s b p a t) (k : Run s b p a u) : t=u :=
  Block.Run.unique g k

theorem Layer.Run.result (h : Calibrated s) (e : b.Valid) (l : Stores s b a x)
    (g : Run s b p a t) :
    Stores s (p.next b) t (p.update x) ∧ a+p.size≤t ∧ ∀ j, j<b.top → bit s t 0 j=bit s a 0 j := by
  obtain ⟨past,y,time⟩ := Block.Run.result h (p.safe e) g
  refine ⟨?_,time,past⟩
  intro j
  by_cases u : j<p.size
  · have k : Local p.fan (fun w => p.logic j (clip p.fan w)) := by
      intro a b e
      exact congrArg (p.logic j) (show clip p.fan a=clip p.fan b by
        funext i;unfold clip;split;exact e _ (by assumption);rfl)
    rw [Layout.get,if_pos (show j<(p.next b).size from u)]
    change bit s t 0 (Block.slot b.top (p.program b) j)=_
    rw [y _ u]
    exact Nor.output (x:=bit s a 0) (r:=0) (w:=fun i => .tap (b.get (p.wire j i))) (y:=fun i => x (p.wire j i)) k (by simp [bit]) (fun _ _ => l _) |>.trans
      (show p.logic j (clip p.fan (fun i => x (p.wire j i)))=p.update x j from (if_pos u).symm)
  simp [Layout.get,Layer.next,Layer.update,clip,u,bit]

end Rule30.Two.Six.Valve.Nor
