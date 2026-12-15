import Rule30.TwoSixValveScoutWrite

/-!
Map the operand and stationary echo shift registers to the
actual discovered sites. The shifts start at discovery time.
No reading of an earlier row is part of the controller.
-/
namespace Rule30.Two.Six.Valve.Scout
open Ray.Field (Board Calibrated)
open Ray (Table Label)
open Pipe (Port)
open Log (address)

def Listen (s : Board) (u : Port) (z : Line) :=
  Found s (u.width+3) z ∧ z.now+u.width≤u.now

def buffer (s : Board) (u : Port) (z : Line) (j : Int) :=
  Pipe.shift (Pipe.live s j) z.now u.width (u.now-z.now)

def raw (s : Board) (u : Port) (z : Line) (j : Nat) := buffer s u z (z.sites j)
def letter (s : Board) (u : Port) (z : Line) (o j : Nat) :=
  let f := raw s u z
  let i := address o j
  Log.triple (f i) (f (i+1)) (f (i+2))

def echo (s : Board) (u : Port) (z : Line) (j : Int) (k : Nat) :=
  Pipe.shift (Pipe.live s (j-↑k)) z.now (u.width-k) (u.now-z.now)

def branch {m : Nat} (s : Board) (u : Port) (z : Line) (p : Table m) (pc : Label m) (j : Nat) :=
  let i := address (Ray.ROM.length m) j
  let site := z.sites i
  let row := buffer s u z
  let x := Echo.mask row site ^^ echo s u z site (Echo.delay row site)
  let y := raw s u z (i+2) || (raw s u z (i+1) ^^ x)
  choose pc (p pc) (if Ray.selects (p pc) then x else y)

variable {s : Board} {u : Port} {z v : Line} {o j k : Nat} {w : List Nat}

theorem Listen.unique (a : Listen s u z) (b : Listen s u v) : z=v := a.1.unique b.1

theorem Listen.shift (h : Listen s u z) (x : Nat → Bool) (l : k≤u.width) :
    Pipe.shift x z.now k (u.now-z.now)=Pipe.shift x 0 k u.now := by
  have a := h.2
  have t := Pipe.armed_late x z.now k (u.now-k) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at t
  exact t

theorem Listen.buffer (h : Listen s u z) : Scout.buffer s u z=Pipe.saved s u := by
  funext j
  exact h.shift _ (Nat.le_refl _)

theorem Listen.raw (h : Listen s u z) (g : Calibrated s) (l : j<u.width+3) :
    Scout.raw s u z j=Pipe.raw s u j := by
  rw [Scout.raw,h.buffer,h.1.taps g j l]
  rfl

theorem Listen.letter (h : Listen s u z) (g : Calibrated s) (l : address o j<u.width) :
    Scout.letter s u z o j=Pipe.letter s u o j := by
  simp only [Scout.letter,Pipe.letter,h.raw g (show address o j<u.width+3 by omega),
    h.raw g (show address o j+1<u.width+3 by omega),
    h.raw g (show address o j+2<u.width+3 by omega)]

theorem Ready.index (h : Ready s o w u) : u.width=address o w.length := by
  obtain ⟨_,_,rfl,_⟩ := h.anchor
  rfl

theorem Ready.value (h : Ready s o w u) (a : Listen s u z) (l : j<w.length) :
    Scout.letter s u z o j=w[j] := by
  rw [a.letter h.good (by rw [h.index];unfold address;omega)]
  exact h.letter l

theorem Ready.choice {m : Nat} (h : Ready s (Ray.ROM.length m) w u) (a : Listen s u z)
    (p : Table m) (pc : Label m) (l : j<w.length) (d : w[j]<6) :
    branch s u z p pc j=select pc w[j] (p pc) := by
  let i := address (Ray.ROM.length m) j
  have b : i<u.width := by rw [h.index];unfold i address;omega
  have g : branch s u z p pc j=Pipe.branch s u p pc j := by
    simp only [branch,Pipe.branch,Pipe.parity,Pipe.answer,echo,Pipe.delayed,
      a.buffer,a.shift _ (Nat.sub_le ..)]
    rw [a.1.taps h.good i (by omega),
      a.raw h.good (show i+1<u.width+3 by omega),a.raw h.good (show i+2<u.width+3 by omega)]
  rw [g]
  obtain ⟨t,r,rfl,_⟩ := h.anchor
  rw [←r.word _ l] at d ⊢
  exact Pipe.selected h.good (Nat.le_trans (by decide) h.enough) p pc d

end Rule30.Two.Six.Valve.Scout
