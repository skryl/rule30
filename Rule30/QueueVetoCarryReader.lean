import Rule30.QueueVetoCarryPanel

/-! Veil arithmetic with taps discovered on the complete alarm row.
The mask of a generated position comes from a literal moving cell
during its producing command, including positions beyond the cut. -/
namespace Rule30.QueueVeto.Carry
open Rotor.Front.Pair.Compass.Queue (Panel Fast.Clock)
open Rotor.Front.Pair.Compass.Queue.Flare
open TrackChime
open HiddenTile.Ivy.Fifo (Word line)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 2300000
open Penta.Veil (rank period base off Key readAt cursor width origin drop tail paint face
  parse issue fee front due digit)
namespace Reader

def mask (c : Fast.Clock) (m : Nat) : Key := fun i =>
  c.row (off m i) (c.tap (rank i))
def Loaded (c : Fast.Clock) (w : Word) :=
  ∀i,∀h : i<w.length,mask c w.length i=w[i]
def head (c : Fast.Clock) (t : Nat) := c.row (readAt t) (c.tap (rank (cursor t)))
def keyAt (c : Fast.Clock) (m e L : Nat) : Key := fun j =>
  c.row (due m e L) (c.tap (rank (e+j)))
def write (p : CTS.Program) (c : Fast.Clock) (t : Nat) := issue p (cursor t) (head c t)
def advance (p : CTS.Program) (c : Fast.Clock) (t : Nat) :=
  let v := write p c t
  let M := keyAt c (origin t) (width t) v.length
  t + 8^(cursor t)*fee (front t) + 8^(width t)*paint 0 M v
def opening (p : CTS.Program) (c : Fast.Clock) (m : Nat) : Nat → Nat
  | 0 => Penta.Veil.start m
  | k+1 => advance p c (opening p c m k)

variable (c : Fast.Clock)

theorem phase (m i t a : Nat) (h : t+base m=2*8^i*a) :
    c.row t (c.tap (rank i))=(mask c m i ^^ decide (a%2=1)) := by
  have z : off m i+base m=period i*(base m/period i+1) := by
    have := Nat.mod_add_div (base m) (period i)
    have := Nat.mod_lt (base m) (Penta.Veil.large i)
    rw [off,Nat.mul_succ];omega
  have eq : t+2^(rank i)*(2*(base m/period i+1))=off m i+2^(rank i)*a := by
    rw [Penta.Veil.scale,←Nat.mul_assoc (2*8^i),show 2*8^i*2=period i by unfold period;omega]
    omega
  have b := c.stride t (rank i) (2*(base m/period i+1))
  rw [eq,c.stride] at b
  simp only [Nat.mul_mod_right,Nat.zero_ne_one,decide_false,Bool.xor_false] at b
  exact b.symm

theorem measured (m e L j : Nat) (l : m≤e) (h : j<L) :
    keyAt c m e L j=mask c m (e+j) := by
  have z : period (e+j)∣due m e L+base m := by
    rw [Penta.Veil.due_eq m e L l (by omega)]
    exact Penta.Veil.period_mono (by omega)
  obtain ⟨a,b⟩ := z
  have g : due m e L+base m=2*8^(e+j)*(2*a) := by
    rw [b,←Nat.mul_assoc (2*8^(e+j)),show 2*8^(e+j)*2=period (e+j) by unfold period;omega]
  rw [keyAt,phase c _ _ _ _ g];simp

theorem encoded (m e : Nat) (v : Word) (l : m≤e) :
    paint 0 (keyAt c m e v.length) v=paint 0 (drop (mask c m) e) v :=
  Penta.Veil.agrees v (fun _ h => measured c _ _ _ _ l h)

theorem physical (m k : Nat) (d : Bool) (w : Word)
    (l : m≤k+(d::w).length) (a : k<m → mask c m k=d) :
    head c (face m k (mask c m) (d::w))=d := by
  let M := mask c m
  rw [head,readAt,(parse m k _ _ l).1]
  obtain ⟨u,b,p⟩ := Penta.Veil.balance (m-k) (drop M k) d w (fun r => a (by omega))
  have z : face m k M (d::w)+8^k+base m=2*8^k*u := by
    rw [Nat.add_right_comm,Penta.Veil.phase,←Nat.mul_succ,Nat.succ_eq_add_one,b,
      Nat.mul_comm 2 (8^k),Nat.mul_assoc]
  rw [phase c _ _ _ _ z]
  exact p

theorem changes (p : CTS.Program) (m k : Nat) (d : Bool) (w : Word)
    (l : m≤k+(d::w).length) (a : k<m → mask c m k=d) :
    advance p c (face m k (mask c m) (d::w))=face m (k+1) (mask c m) (w++issue p k d) := by
  obtain ⟨b,r,t⟩ := parse m k (mask c m) (d::w) l
  rw [advance]
  simp only [write,b,r,t,physical c m k d w l a,Penta.Veil.front_digit m k _ d w l,
    encoded c _ _ _ l,Penta.Veil.pop_cost]
  rw [show k+(d::w).length=k+1+w.length by simp;omega,
    Penta.Veil.append_cost _ _ _ _ _ (by rw [List.length_cons] at l;omega)]

end Reader

end Rule30.QueueVeto.Carry
