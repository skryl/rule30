import Rule30.PentaShadeLoad

namespace Rule30.Penta.Shade
open Rotor.Front.Pair.Compass.Queue (Panel)
open HiddenTile.Ivy.Fifo (Word line)
open Veil (Key R rank period base)
set_option Elab.async false
variable {w z v : Word} {k i j s m t n : Nat} {p : CTS.Program} {q : Panel}

def start (q : Panel) (w z : Word) := seed q w z + base w.length

theorem literal (q : Panel) (s m i : Nat) :
    Veil.mask q m (s+base m) i=carrier q s i := by
  have h : base m+Veil.off m i=2^(rank i)*(2*(base m/period i+1)) := by
    have := Nat.mod_add_div (base m) (period i)
    have := Nat.mod_lt (base m) (Veil.large i)
    rw [Veil.scale,←Nat.mul_assoc (2*8^i),show 2*8^i*2=period i by unfold period;omega]
    rw [Nat.mul_succ,Veil.off]
    omega
  rw [Veil.mask,Nat.add_assoc,h,q.stride,carrier]
  simp

theorem loaded (q : Panel) (w z : Word) : Veil.Loaded q w (start q w z) := by
  intro i e
  rw [start,literal,given q w z (by simp;omega : i<(w++z).length),List.getElem_append_left e]

theorem extra (q : Panel) (w z : Word) (e : i<z.length) :
    Veil.mask q w.length (start q w z) (w.length+i)=z[i] := by
  have h : w.length+i<(w++z).length := by simp [e]
  rw [start,literal,given q w z h,List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]

theorem reset (q : Panel) (w z : Word) :
    q.after (row q w z) (base w.length)=q.stream (start q w z) := q.clock ..

def opening (p : CTS.Program) (q : Panel) (x : Row) (m k : Nat) :=
  Veil.opening p q (q.after x (base m)) m k

def clock (p : CTS.Program) (q : Panel) (w z : Word) (k : Nat) :=
  opening p q (row q w z) w.length k

theorem alignment (p : CTS.Program) (q : Panel) (w z : Word) (k : Nat) :
    clock p q w z k=Veil.opening p q (q.stream (start q w z)) w.length k := by
  rw [clock,opening,reset]

theorem source (q : Panel) (z : Word) (h : line p w k≠[]) :
    q.after (row q w z) (base w.length+Veil.readAt (clock p q w z k)) (q.tap (rank k))=
      (line p w k).head?.getD false := by
  have l := loaded q w z
  have a := Veil.read_phase p q w l k h
  rw [Veil.head,(Veil.layout p q w l k (Veil.earlier_live p w k h)).1] at a
  rw [q.plus,reset,alignment]
  exact a

end Rule30.Penta.Shade
