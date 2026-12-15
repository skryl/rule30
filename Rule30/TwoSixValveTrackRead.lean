import Rule30.TwoSixValveTrackReady

/-!
The acceptance is known while its current row is visible.
Latch operands and alarm immediately. The stationary echo
still controls the branch one or two ticks later.
-/
namespace Rule30.Two.Six.Valve.Track
open Ray (Label Table)
open Ray.Field (Board Calibrated)
open Log (address)

def letter (s : Board) (u : Port) (z : Line) (o j : Nat) :=
  let f := raw s z u.now
  let i := address o j
  Log.triple (f i) (f (i+1)) (f (i+2))

def echo (s : Board) (u : Port) (site : Int) :=
  let x := (s.after u.now).row
  let k := Echo.delay x site
  Echo.mask x site ^^ Pipe.live s (site-↑k) (u.now+k)

def branch {m : Nat} (s : Board) (u : Port) (z : Line) (p : Table m) (pc : Label m) (j : Nat) :=
  let i := address (Ray.ROM.length m) j
  let x := echo s u (z.sites i)
  let y := raw s z u.now (i+2) || (raw s z u.now (i+1) ^^ x)
  choose pc (p pc) (if Ray.selects (p pc) then x else y)

variable {s : Board} {u : Port} {z : Line} {o i j m : Nat} {w : List Nat}

theorem stationary (s : Board) (t k : Nat) (j : Int) :
    Pipe.live s (j-↑k) (t+k)=run (s.after t).row k j := by
  have g := congrFun (Ruler.add s.row t k) (j-↑k)
  rw [Ruler.frame,Ruler.frame,show j-↑k+↑k=j by omega] at g
  exact g

theorem parity (s : Board) (u : Port) (j : Int) :
    echo s u j=(s.after u.now).row j := by
  unfold echo
  simp only [stationary,Echo.local_sample]
  exact (show ∀ x y : Bool, (x ^^ (x ^^ y))=y by decide) _ _

theorem Listen.raw_eq (h : Calibrated s) (e : Listen s u z) (l : i<u.width+3) :
    raw s z u.now i=(s.after u.now).read i := by
  rw [raw,e.1.taps h l,←Pipe.read h]
  rfl

theorem Ready.value (h : Ready s o w u) (e : Listen s u z) (l : j<w.length) :
    letter s u z o j=w[j] := by
  have t := h.index
  have b : address o j<u.width := by unfold address at *;omega
  rw [←h.tape.word j l]
  simp only [letter,Log.cell,e.raw_eq h.valid.1 (show address o j<u.width+3 by omega),
    e.raw_eq h.valid.1 (show address o j+1<u.width+3 by omega),
    e.raw_eq h.valid.1 (show address o j+2<u.width+3 by omega)]

theorem Ready.choice (h : Ready s (Ray.ROM.length m) w u) (a : Listen s u z)
    (p : Table m) (pc : Label m) (l : j<w.length) (d : w[j]<6) :
    branch s u z p pc j=select pc w[j] (p pc) := by
  let i := address (Ray.ROM.length m) j
  have b : i<u.width := by rw [h.index];unfold i address;omega
  have x : echo s u (z.sites i)=(s.after u.now).read i := by
    rw [parity,a.1.taps h.valid.1 (by omega),Ray.Field.Board.read,h.valid.1.stable]
  have q := h.tape.word j l
  have r : Log.cell (s.after u.now) (Ray.ROM.length m) j<6 := by rw [q];exact d
  have v : ∀ x y z t : Bool, Log.triple x y z<6 →
      (if t then x else z || (y ^^ x))=zero (Log.triple x y z) t := by decide
  change choose pc (p pc) (if Ray.selects (p pc) then echo s u (z.sites i) else
    raw s z u.now (i+2) || (raw s z u.now (i+1) ^^ echo s u (z.sites i)))=_
  rw [x,a.raw_eq h.valid.1 (by omega),a.raw_eq h.valid.1 (by omega),
    v _ _ _ _ r,Valve.selection,←q]
  rfl

end Rule30.Two.Six.Valve.Track
