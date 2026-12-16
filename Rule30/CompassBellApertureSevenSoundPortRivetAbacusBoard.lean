import Rule30.CompassBellApertureSevenSoundPortRivetAbacusTime

/-! The installer places one literal high-or-low pin per data bit.
Each later binary choice has its own moving return and a buffer
protecting the early views and their stored zeros. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Abacus
open Compass.Pulse (Word)
open Tally (Data)

def spacing (m : Nat) := 1024+2*first m
def base (m i : Nat) := sender m+1+↑(spacing m*(i+1) : Nat)
def flag (u : Bool) := 2+16*u.toNat

def stock (p : Data) (w : Word) (k : Nat) :=
  let n := spacing w.length
  if k<n then (Tally.lane p).testBit k
  else match w[k/n-1]? with
    | some u => (flag u).testBit (k%n)
    | none => false

def board (p : Data) (w : Word) : Row := fun j =>
  let d := sender w.length
  if j≤d then lay d 8 0 j else stock p w (j-d-1).toNat

structure Install (x : Row) (p : Data) (w : Word) : Prop where
  lower : Lower x (sender w.length) 8
  pins : Has x (sender w.length+1) (spacing w.length) (Tally.lane p)
  bank : ∀i : Nat,∀l : i<w.length,Has x (base w.length i) (spacing w.length) (flag w[i])

variable {x : Row} {p : Data} {w : Word} {i m t : Nat}

theorem mounted (p : Data) (w : Word) : Install (board p w) p w := by
  constructor
  · intro i
    rw [board,if_pos (by omega),lower]
  · intro i l
    rw [board,if_neg (by omega),show
      (sender w.length+1+↑i-sender w.length-1).toNat=i by omega]
    exact (if_pos l).symm
  intro i l j r
  unfold base
  rw [board,if_neg (by omega),show
    (sender w.length+1+↑(spacing w.length*(i+1):Nat)+↑j-sender w.length-1).toNat=
      spacing w.length*(i+1)+j by omega]
  have b : 0<spacing w.length := by unfold spacing;omega
  have a : spacing w.length≤spacing w.length*(i+1) := by rw [Nat.mul_succ];omega
  simp only [stock,if_neg (show ¬spacing w.length*(i+1)+j<spacing w.length by omega),
    Nat.mul_add_div b,Nat.div_eq_of_lt r,Nat.add_zero,Nat.add_sub_cancel,
    List.getElem?_eq_getElem l,Nat.mul_add_mod,Nat.mod_eq_of_lt r]

theorem Install.sender (h : Install x p w) : Tally.Start x (Abacus.sender w.length) p :=
  ⟨h.lower,fun i l=>h.pins i (by unfold spacing;omega)⟩

theorem Install.raw (h : Install x p w) :
    x (Abacus.sender w.length+11)=p.1 ∧ x (Abacus.sender w.length+17)=p.2 ∧
    x (Abacus.sender w.length+22)=true ∧
    ∀i : Nat,∀l : i<w.length,x (base w.length i+4)=w[i] := by
  have read (i : Nat) (l : i<46) :
      x (Abacus.sender w.length+1+↑i)=(Tally.lane p).testBit i :=
    (h.sender.code _ l).symm
  have a := read 10 (by decide)
  have b := read 16 (by decide)
  have c := read 21 (by decide)
  have q : (Tally.lane p).testBit 10=p.1 ∧ (Tally.lane p).testBit 16=p.2 ∧
      (Tally.lane p).testBit 21=true := by
    rcases p with ⟨u,v⟩
    cases u <;> cases v <;> decide
  refine ⟨?_,?_,?_,?_⟩
  · simpa using a.trans q.1
  · simpa using b.trans q.2.1
  · simpa using c.trans q.2.2
  intro i l
  have z : ∀u,(flag u).testBit 4=u := by decide +kernel
  simpa using (h.bank i l 4 (by unfold spacing;omega)).symm.trans (z w[i])

end Abacus

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
