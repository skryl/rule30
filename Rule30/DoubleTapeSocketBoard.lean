import Rule30.DoubleTapeSocket

/-! The selected digit is the literal selector wire of the
stationary multiplexer. The two data wires are complements.
A geometric endpoint above the signed operand independently
specifies the number of whole operations before zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket
open Ruler
open Direction (Timer prepared loadCount)
open Rhythm (Core)
set_option Elab.async false

def anchor (r : Nat → Int) (k : Nat) := r k-10

def source (p u v : Bool) (r : Nat → Int) (k b : Nat) : Row := fun i =>
  if i<r k then !(atPhase p u v b (r k+1)) else atPhase p u v b i

def board (p u v : Bool) (r : Nat → Int) (k n b : Nat) :=
  clear (Rhythm.mount (source p u v r k b) (anchor r k))
    (rightCell 201 (Direction.count n))

variable {p u v : Bool} {r : Nat → Int} {k n b : Nat}

theorem Generator.core (g : Generator p u v r) (k n b : Nat) :
    Core (board p u v r k n b) (anchor r k) := by
  have lt := g.low k
  apply (Rhythm.mount.ready _ _).copy
  intro j hj
  rw [board,clear,if_neg (by unfold anchor at hj;unfold rightCell;omega)]

theorem Generator.high (_g : Generator p u v r) (k n b : Nat) (i : Int) (hi : r k≤i) :
    board p u v r k n b i=
      clear (atPhase p u v b) (rightCell 201 (Direction.count n)) i := by
  rw [board,clear,clear]
  split
  · rfl
  rw [Rhythm.mount.high _ _ _ (by unfold anchor;omega),
    source,if_neg (by omega)]

theorem Generator.lower (g : Generator p u v r) (k n b : Nat)
    (i : Int) (lo : r k≤i) (hi : i<201) :
    board p u v r k n b i=atPhase p u v b i :=
  (g.high k n b _ lo).trans (if_neg (by unfold rightCell;omega))

theorem Generator.timer (g : Generator p u v r) (k n b : Nat) :
    Timer (board p u v r k n b) n p u v := by
  have lt := g.low k
  apply (loadCount.ready n p u v).timer.copy
  intro i hi
  rw [g.high k n b _ (by omega),Direction.loadCount,clear,clear,
    atPhase.high p u v b i hi]

theorem Generator.pins (g : Generator p u v r) (k n b : Nat) :
    let x := board p u v r k n b
    x (r k-1)=(!x (r k+1)) ∧ x (r k)=atPhase p u v b (r k) ∧
      x (r k+1)=atPhase p u v b (r k+1) := by
  have lt := g.low k
  have c := g.lower k n b (r k+1) (by omega) (by omega)
  refine ⟨?_,g.lower k n b _ (by omega) (by omega),c⟩
  rw [c,board,clear,if_neg (by unfold rightCell;omega),
    Rhythm.mount.high _ _ _ (by unfold anchor;omega),source,if_pos (by omega)]

theorem Generator.read (g : Generator p u v r) (k n b : Nat) :
    let x := board p u v r k n b
    Rhythm.signal x (anchor r k) 0=(x (r k) ^^ x (r k+1)) := by
  let x := board p u v r k n b
  change run x 5 (anchor r k+8)=_
  rw [(g.core k n b).write.2.1,Rhythm.data,anchor,show r k-10+9=r k-1 by omega,
    Int.sub_add_cancel,show r k-10+11=r k+1 by omega,(g.pins k n b).1]
  cases board p u v r k n b (r k) <;> cases board p u v r k n b (r k+1) <;> rfl

theorem Generator.switch (g : Generator p u v r) (k n b : Nat) :
    let x := board p u v r k n b
    let y := board p u v r k n (b+2^k)
    y (r k)=(!x (r k)) ∧ (∀ i≠r k, y i=x i) ∧
    Rhythm.signal y (anchor r k) 0=(!Rhythm.signal x (anchor r k) 0) := by
  have lt := g.low k
  have f := g.digit b k
  have edge : board p u v r k n (b+2^k) (r k)=(!board p u v r k n b (r k)) := by
    rw [g.lower _ _ _ _ (by omega) (by omega),g.lower _ _ _ _ (by omega) (by omega)]
    exact (show ∀ x y : Bool, x≠y → x=(!y) by decide) _ _ f.1
  have same (j : Int) (ne : j≠r k) :
      board p u v r k n (b+2^k) j=board p u v r k n b j := by
    rw [board,board,clear,clear,Rhythm.mount,Rhythm.mount,source,source,
      f.2 (r k+1) (by omega)]
    by_cases low : j<r k
    · rw [if_pos low,if_pos low]
    rw [f.2 j (by omega)]
  refine ⟨edge,same,?_⟩
  dsimp only
  rw [g.read,g.read,edge,same _ (by omega)]
  cases board p u v r k n b (r k) <;> cases board p u v r k n b (r k+1) <;> rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket
