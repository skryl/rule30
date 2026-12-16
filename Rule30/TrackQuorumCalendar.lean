import Rule30.TrackQuorumProbe
import Rule30.TrackPairReadSerial

/-! One candidate gets one block of strobes. The two fixed marker
positions in the block have residues 0 and 2 modulo 3. Sampling
the chosen ray at residue 1 still visits every stream phase in a
cycle, since the cycle has power-of-two length. -/
namespace Rule30.TrackQuorum.Fast
open Rotor.Front.Pair.Compass
open Queue (Panel panel)
open Pulse (Word)
open TrackPairRead (delay written)
open TrackPairRead.Serial (proposal short mark markSize unpack decode ready)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

def width (n : Nat) := 2^(3*n+3)
def base (z : Word) := width z.length * mark z
def rank (z : Word) := 3*(proposal z).length
def length (z : Word) := width (proposal z).length
def first (z : Word) := 3*base z
def last (z : Word) := 3*(base z+length z)-1

def label (t : Nat) : Word :=
  let n := ((t/3)/8).log2/4
  unpack n (t/3/width n)

variable {z : Word} {t : Nat}

theorem room (z : Word) : 0<length z ∧ length z≤width z.length :=
  ⟨Nat.two_pow_pos _,Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (short z)) _)⟩

theorem band (z : Word) :
    8*2^(4*z.length)≤base z ∧ base z+length z≤8*2^(4*z.length+1) := by
  have e : width z.length=8*2^(3*z.length) := by rw [width,Nat.pow_add,Nat.mul_comm]
  have a := Nat.mul_le_mul_left (width z.length) (markSize z).1
  have b := Nat.mul_le_mul_left (width z.length) (markSize z).2
  have c := (room z).2
  rw [Nat.mul_succ] at b
  rw [show 4*z.length=3*z.length+z.length by omega, Nat.pow_add,
    Nat.add_assoc (3*z.length),Nat.pow_add 2 (3*z.length) (z.length+1),
    ←Nat.mul_assoc,←Nat.mul_assoc 8,←e]
  unfold base
  omega

theorem labelWithin (a : first z≤t) (b : t≤last z) : label t=z := by
  obtain ⟨p,r⟩ := room z
  obtain ⟨u,v⟩ := band z
  unfold first at a
  unfold last at b
  have e : ((t/3)/8).log2=4*z.length := by
    have h := Nat.two_pow_pos (4*z.length)
    have d : (t/3)/8≠0 := by omega
    have f := (Nat.le_log2 d).mpr (show 2^(4*z.length)≤(t/3)/8 by omega)
    have g := (Nat.log2_lt d).mpr (show (t/3)/8<2^(4*z.length+1) by omega)
    omega
  have d : t/3/width z.length=mark z := by
    rw [show t/3=base z+(t/3-base z) by omega,base,
      Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by unfold base at *;omega),Nat.add_zero]
  simp only [label,e,Nat.mul_div_cancel_left _ (by decide : 0<4),d,decode]

theorem order (z : Word) : first z<last z ∧ first z%3=0 ∧ last z%3=2 := by
  have p := (room z).1
  unfold first last
  omega

def third (m r : Nat) :=
  if r%3=1 then r else if (r+m)%3=1 then r+m else r+m+m

theorem odd (k : Nat) : 2^k%3=1 ∨ 2^k%3=2 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ];omega

theorem cover (m r : Nat) (a : m%3=1 ∨ m%3=2) (l : r<m) :
    third m r<3*m ∧ third m r%3=1 ∧ third m r%m=r := by
  unfold third
  split
  · exact ⟨by omega,by omega,Nat.mod_eq_of_lt l⟩
  split
  · exact ⟨by omega,by omega,by rw [Nat.add_mod_right,Nat.mod_eq_of_lt l]⟩
  exact ⟨by omega,by omega,by rw [Nat.add_mod_right,Nat.add_mod_right,Nat.mod_eq_of_lt l]⟩

def waitTime (p : CTS.Program) (z : Word) := delay (proposal z) (written p (proposal z))
def day (p : CTS.Program) (z : Word) (i : Nat) :=
  first z+third (length z) ((waitTime p z+i)%length z)

theorem dayBounds (p : CTS.Program) (z : Word) (i : Nat) :
    first z<day p z i ∧ day p z i<last z ∧ day p z i%3=1 := by
  obtain ⟨u,v,_⟩ := cover (length z) _ (odd _) (Nat.mod_lt (waitTime p z+i) (room z).1)
  unfold day first last
  omega

theorem phase (p : CTS.Program) (z : Word) (i : Nat) :
    day p z i%length z=(waitTime p z+i)%length z := by
  have f : length z ∣ first z := Nat.dvd_mul_left_of_dvd
    (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (short z)) 3)) _) 3
  obtain ⟨m,e⟩ := f
  rw [day,e,Nat.mul_add_mod_self_left]
  exact (cover _ _ (odd _) (Nat.mod_lt _ (room z).1)).2.2

end Rule30.TrackQuorum.Fast
