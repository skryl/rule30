import Rule30.TrackSpoolDuoPathContact

/-! The strip selected by the observer is the same after the edit,
even on the opposite side of the reset. Its second decision reverses. -/
namespace Rule30.TrackSpool.Duo.Twins.Path.Hit
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open Quad (Q)
open Quad.Cut (Changed)
set_option Elab.async false
set_option maxHeartbeats 420000

variable {n : Nat} (p : Program (Fin n)) (q : Fin n)
    (z : Int) (m r : Nat) (y : Row)

def inspect (g : Bool) :=
  pins y (seam p q g z m r+↑(date p q m 2))

def decision :=
  let j := date p q m 2
  controls p q z m r j y (Rule30.step y)

theorem choose :
    let f := inspect p q z m r y
    decision p q z m r y=⟨(f false).lo,(f (f false).lo).hi⟩ := by
  simp only [decision,inspect,pins,controls,Int.natCast_add,Int.natCast_one]
  have a (b d : Int) : b-6+(d+1)=b+d-6+1 := by omega
  have b (c d : Int) : c-12+d=c+d-12 := by omega
  rw [a,b]

variable {p q z m r y} {x : Row} {i : Nat}
    {v l : Tape n} {t : Sym (Cell n)} {g : Bool}

theorem protectedPin (i : Nat) :
    let w := l++t::v
    let j := date p q w.length 2
    inspect p q z w.length l.length (trial p q true w x z i) false=
      inspect p q z w.length l.length (run x j) false := by
  let w := l++t::v
  let j := date p q w.length 2
  let a := seam p q false z w.length l.length
  have away : z-↑((header p q true w).length+i)<a-12 := by
    have h := Nat.mul_le_mul_left (Duo.width (Twin.symbols n) (radius p q))
      (show l.length≤w.length by simp [w])
    rw [header,if_pos rfl,List.length_append,List.length_append,(Quad.start _).1,
      record,total,show separator.length=53 from rfl]
    simp only [a,seam,Duo.finish,atStrip,Bool.false_eq_true,↓reduceIte]
    omega
  have same (r : Int) (h : a-12≤r) :
      trial p q true w x z i (r+↑j)=run x j (r+↑j) :=
    Strike.untouched (x:=x) (e:=extent p q w.length+1) (Int.lt_of_lt_of_le away h)
  change pins _ (a+↑j)=pins _ (a+↑j)
  simp only [pins,Rule30.step]
  have equal (b : Int) (h : a-12+↑j≤b) :
      trial p q true w x z i b=run x j b := by
    simpa using same (b-↑j) (by omega)
  rw [equal _ (by omega),equal _ (by omega),equal _ (by omega),equal _ (by omega)]

theorem changed (d : Ready p q x z (l++t::v))
    (k : Changed true zero (record p q g l) i (scan (gateAt p q g) zero l))
    (h : i<(record p q g l).length)
    (a : (scan (gateAt p q g) zero l).lo=g)
    (b : (decision p q z (l++t::v).length l.length (run x (date p q (l++t::v).length 2))).lo=g) :
    let w := l++t::v
    let Y := trial p q g w x z i
    decision p q z w.length l.length Y=Pair.changed (scan (gateAt p q g) zero l) := by
  let w := l++t::v
  let Y := trial p q g w x z i
  have f : inspect p q z w.length l.length Y g=Pair.changed (scan (gateAt p q g) zero l) :=
    read d k h
  have same : (inspect p q z w.length l.length Y false).lo=g := by
    cases g
    · rw [f];exact a
    rw [choose] at b
    unfold Y
    rw [protectedPin]
    exact b
  change decision p q z w.length l.length Y=_
  simp only [choose,same,f]
  simp [Pair.changed,a]

end Rule30.TrackSpool.Duo.Twins.Path.Hit
