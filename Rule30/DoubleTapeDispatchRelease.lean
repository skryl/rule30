import Rule30.DoubleTapeDispatchLoad

/-! Release the selected physical carry into a fresh guarded
command. One edit at the copy of that carry reverses the command
and preserves the entire next tape, including its guard. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Loop
open Ruler
open Routing.Op (LeftEq Pins)
open Two.Feedback.Five
set_option Elab.async false

def width (c : Bool) := if c then 2 else 1
def ticks (c : Bool) := if c then 145 else 138
def cargo (c p b : Bool) := b.toNat ||| (packet c p <<< width c)
def spent (c p b : Bool) := evolve (cargo c p b) 35 ^^^ 2^(width c+pivot c-70)
def release (c b : Bool) := load (cargo c false b) (ticks c) (width c)
def swapped (x : Row) (c : Bool) := toggle (frame x 7) 0 c

def Reached (x target : Row) (q : Bool) := LeftEq x target ∧ x 0=q ∧ x 1=true

def Transfer (x : Row) (c p : Bool) :=
  let y := frame x 7
  Dual y 0 c p ∧ wire y 0 c=p ∧
  wire y 0 false=carryA y 0 ∧ wire y 0 true=carryB y 0 ∧
  raw (swapped x c) 0 c=(!p) ∧
  ∀ i≠address 0 c, swapped x c i=frame x 35 i

theorem lengths (c : Bool) :
    35≤ticks c ∧ width c+pivot c=2*ticks c ∧ 1≤width c := by
  cases c <;> decide

private theorem table (c p b : Bool) :
    let y := evolve (cargo c p b) (ticks c)
    let z := evolve (spent c p b) (ticks c-35)
    y.testBit 0=(p ^^ b) ∧ y.testBit 1=true ∧
      z.testBit 0=((!p) ^^ b) ∧ z.testBit 1=true := by
  decide +revert +kernel

variable {x target : Row} {c p b : Bool} {k : Nat}

theorem release.pins (c b : Bool) (e : Pins x k target) :
    Pins (release c b x) (width c+k) (release c b target) :=
  load.pins _ _ _ (by have := lengths c;omega) e

theorem transfer (m : Fits x 0 305 (packet c p)) : Transfer x c p := by
  let z : Row := fun i => if i<0 then Direction.Cascade.profile 0 i else x i
  have command : z 0=c := by
    simpa [z] using (m 0 (by decide)).trans (pattern c p).1
  have guard : z 1=true := by
    have a := m 1 (by decide)
    rw [show (0:Int)+↑(1:Nat)=1 by omega] at a
    exact a.trans (by cases c <;> cases p <;> decide)
  have l : Launch z 0 c := ⟨fun _ hi => if_pos hi,command,guard⟩
  have d : deck z 0 0 c p := by
    rw [deck,show edge 0 0=0 by unfold edge;omega,Nat.mul_zero,Ruler.origin]
    refine ⟨l.tail,?_⟩
    intro i hi
    exact (if_neg (by omega)).trans (m i hi)
  have a := d.live
  rw [opening,Nat.mul_zero,Nat.zero_add,show edge 0 0=0 by unfold edge;omega] at a
  have xz (t : Nat) (i : Int) (lo : 0≤i) : frame x t i=frame z t i :=
    Ruler.same (fun _ hi => (if_neg (by omega)).symm) t i lo
  have eq (q : Bool) : wire (frame x 7) 0 q=wire (frame z 7) 0 q := by
    rw [wire,wire,raw,raw,←Ruler.add,←Ruler.add]
    exact congrArg Bool.not (xz _ _ (by have := pivot.bounds q;unfold address;omega))
  have f : Fits (frame x 7) 0 291 (lamp c p) := fun i hi =>
    (xz _ _ (by omega)).trans (a.1 i hi)
  have w := (eq c).trans a.outgoing
  refine ⟨controls f,w,?_,?_,(toggle.changes _ _ _).1.trans (congrArg Bool.not w),?_⟩
  · rw [eq,a.copies.1,carryA,carryA,←Ruler.add,←Ruler.add,xz _ _ (by decide)]
  · rw [eq,a.copies.2,carryB,carryB,←Ruler.add,←Ruler.add,xz _ _ (by decide)]
  intro i ne
  rw [swapped,(toggle.changes _ _ _).2 _ ne,←Ruler.add]

theorem release.present (a : LeftEq x (release c b target)) (m : Fits x 0 305 (packet c p)) :
    Fits x (-↑(width c)) (width c+305) (cargo c p b) ∧
    LeftEq (Guarded.after x (ticks c) (width c)) target := by
  have l := lengths c
  have low : Fits x (-↑(width c)) (width c) b.toNat := by
    intro i hi
    rw [load.start a (by omega) i hi,cargo,Nat.testBit_or,Nat.testBit_shiftLeft,
      decide_eq_false (show ¬width c≤i by omega),Bool.false_and,Bool.or_false]
  have s : b.toNat<2^width c := by cases c <;> cases b <;> decide
  have stop : -(width c:Int)+↑(width c)=0 := by omega
  have all := low.join (n:=305) (v:=packet c p) (by rwa [stop]) s
  refine ⟨all,load.endTape a ?_⟩
  rw [←l.2.1]
  apply low.join _ s
  rw [stop]
  intro i hi
  exact (m i (by have := pivot.bounds c;omega)).trans (shared c p false i hi)

theorem release.changed (m : Fits x (-↑(width c)) (width c+305) (cargo c p b)) :
    Fits (swapped x c) (-↑(width c)) (width c+235) (spent c p b) := by
  have bound := pivot.bounds c
  intro i hi
  rw [spent,Nat.testBit_xor,Nat.testBit_two_pow,←read m _ _ (by omega)]
  by_cases eq : width c+pivot c-70=i
  · rw [decide_eq_true eq,Bool.xor_true,show -(width c:Int)+i=address 0 c by
      unfold address;omega,swapped,toggle,Direction.Cascade.force,if_pos rfl,wire,raw,←Ruler.add]
  rw [decide_eq_false eq,Bool.xor_false,swapped,(toggle.changes _ _ _).2 _
    (by unfold address;omega),←Ruler.add]

theorem release.send (a : LeftEq x (release c b target)) (m : Fits x 0 305 (packet c p)) :
    Transfer x c p ∧
    Reached (Guarded.after x (ticks c) (width c)) target (p ^^ b) ∧
    Reached (Guarded.after (swapped x c) (ticks c-35) (width c)) target ((!p) ^^ b) := by
  obtain ⟨f,low⟩ := present a m
  have g := changed f
  have s := lengths c
  have bound := pivot.bounds c
  obtain ⟨u,v,r,h⟩ := table c p b
  have tr := transfer m
  refine ⟨tr,⟨low,?_,?_⟩,?_,?_,?_⟩
  · rw [Guarded.after,shift,Int.zero_add,←Int.add_zero (-↑(width c):Int)]
    exact (read f _ 0 (by omega)).trans u
  · rw [Guarded.after,shift,Int.add_comm]
    exact (read f _ 1 (by omega)).trans v
  · intro i hi
    rw [←low _ hi,Guarded.after,Guarded.after,shift,shift,
      show ticks c=35+(ticks c-35) by omega,Ruler.add,
      show 35+(ticks c-35)-35=ticks c-35 by omega]
    apply light_cone
    intro j _ _
    exact tr.2.2.2.2.2 j (by unfold address;omega)
  · rw [Guarded.after,shift,Int.zero_add,←Int.add_zero (-↑(width c):Int)]
    exact (read g _ 0 (by omega)).trans r
  rw [Guarded.after,shift,Int.add_comm]
  exact (read g _ 1 (by omega)).trans h

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Loop
