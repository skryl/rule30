import Rule30.DoubleTapePentRadixFifoLoop

/-!
One serial input cell for every two-bit value. Immediately before
the reads, two pending sites hold the pair. Replacing either bit
during its own read is allowed for every initial packet.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Register
open Two.Feedback Control Routing.Op Rule30.Packet Rule30.Plan.Packed
set_option Elab.async false

def rest := [497618,140453]
def words := 434756::308912::rest
def number (q : Bits) : State := [3,4,2,0][idx q]!
def width (q : Bits) := [17,13,17,15][idx q]!
def code (q : Bits) := [114785,3425,53345,22881][idx q]!
def low (q : Bits) := if q.1 then 6 else 5
def data (q : Bits) := [3,46,19,62][idx q]!
def replace (x : Row) (a : Bool) : Row := fun j => if j= -256 then a else x j
def second (x : Row) (a : Bool) := run (replace x a) 4
def write (x : Row) (b : Bits) := replace (second x b.1) b.2
def Released (x y : Row) (s : State) :=
  Five.Held (shift x (-248)) (Dense.load words y) s

structure First (x y : Row) (q : Bits) : Prop where
  data : Has x (-264) (width q) (code q)
  lane : LeftEq (shift (run x 4) (-260)) (Dense.load rest y)

structure Last (x y : Row) (q : Bits) : Prop where
  data : Has x (-260) (low q) (Register.data q)
  lane : LeftEq (shift x (-260)) (Dense.load rest y)

theorem safe : words.all Dense.safe=true := by decide +kernel

variable {x y : Row} {s : State} {q : Bits} {a b : Bool}

private def n (s : State) := [8,10,10,8,9][s.val]!
private def v (s : State) := [167,103,263,34,386][s.val]!
private def steps (s : State) :=
  Stride.parse ["33313","13333","13333","33331","31333"][s.val]!

private theorem checked (s : State) :
    let u := join 1 19 434756 (Five.packet s)
    Stride.checkSteps (form (pair s)) 7 27 u (Stride.parse "3333")=true ∧
    Stride.checkSteps (v s) (n s) 27 u (steps s)=true ∧
    Stride.elapsed (steps s)=13 ∧
    Stride.checkSteps (code (pair s)) (width (pair s)) (19+n s)
      (join 1 19 308912 (v s)) (Stride.parse "333")=true := by
  decide +revert +kernel

private theorem one (x : Row) (n : Int) :
    Recurrent.frame (shift x (-n)) 1=shift (run x 13) (-(n+6)) := by
  funext j
  change run (fun k => x (k-n)) 13 (j-6)=run x 13 _
  rw [Recurrent.translate]
  congr 1;omega

theorem Released.pending (h : Released x y s) :
    run x 12 (-253)=(pair s).1 ∧ run x 12 (-250)=(pair s).2 := by
  have a : Has (shift x (-248)) (-19) 19 434756 :=
    (readied (y:=Dense.load (308912::rest) y)
      (Dense.shielded (q:=434756) (by decide +kernel)) h.base).1
  have v := Stride.sound (a.append h.data) (checked s).1
  have w (i : Nat) (hi : i<7) : (form (pair s)).testBit i=run x 12 (-255+i) := by
    rw [v _ hi]
    change run (fun j => x (j-248)) 12 (-19+12+↑i)=_
    rw [Recurrent.translate]
    congr 1;omega
  refine ⟨(w 2 (by decide)).symm.trans ?_,(w 5 (by decide)).symm.trans ?_⟩ <;>
    clear h a v w <;> revert s <;> decide +kernel

theorem Released.first (h : Released x y s) : First (run x 22) y (pair s) := by
  obtain ⟨u,l⟩ := readied (y:=Dense.load (308912::rest) y)
    (Dense.shielded (q:=434756) (by decide +kernel)) h.base
  have f : Has (shift x (-248)) (-19) 19 434756 := u
  obtain ⟨_,a,b,c⟩ := checked s
  have e := Stride.sound (f.append h.data) a
  rw [b] at e
  have z : Has (Recurrent.frame (shift x (-248)) 1) 0 (n s) (v s) := by
    intro i hi
    rw [e _ hi,Recurrent.frame]
    congr 1;omega
  have l' : LeftEq (Recurrent.frame (shift x (-248)) 1) (Dense.load (308912::rest) y) := by
    intro j hj
    have d := l j hj
    change run _ 13 (j+13-19)=_ at d
    rw [show j+13-19=j-6 by omega] at d
    exact d
  rw [one x 248,show (248:Int)+6=254 by decide] at l' z
  obtain ⟨u',l''⟩ := readied (y:=Dense.load rest y)
    (Dense.shielded (q:=308912) (by decide +kernel)) l'
  have w : Has (shift (run x 13) (-254)) (-19) 19 308912 := u'
  have d := Stride.sound (w.append z) c
  constructor
  · intro i hi
    rw [d _ hi]
    change run (fun j => run x 13 (j-254)) 9 (-19+9+↑i)=_
    rw [Recurrent.translate,←run_add]
    congr 1;omega
  have k : LeftEq (Recurrent.frame (shift (run x 13) (-254)) 1) (Dense.load rest y) := by
    intro j hj
    have m := l'' j hj
    change run _ 13 (j+13-19)=_ at m
    rw [show j+13-19=j-6 by omega] at m
    exact m
  rw [one (run x 13) 254,show (254:Int)+6=260 by decide,←run_add] at k
  rw [←run_add]
  exact k

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Register
