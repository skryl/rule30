import Rule30.TrackPairReadControl

/-! The low bit of the current strobe enumerates labels. Each
proposal recurs on an entire arithmetic progression, so positive
examples will give bounded gaps between high observations. -/
namespace Rule30.TrackPairRead.Control
open Rotor.Front.Pair.Compass
open Queue (panel body)
open Pulse (Word)
open Serial (scale unpack mark)
set_option Elab.async false
set_option maxHeartbeats 2000000

def rank (u : Nat) := Wide.drop u-1

theorem oddShift (e k : Nat) :
    let u := 2^e*(2*k+1)
    (u-1 ^^^ u)+1=2^(e+1) := by
  induction e with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul,Nat.add_sub_cancel]
    have a := Wide.lowXor (2*k)
    have b : (2*k ^^^ 2*k+1)/2=0 := by
      rw [Nat.xor_div_two,show (2*k+1)/2=2*k/2 by omega,Nat.xor_self]
    omega
  | succ e ih =>
    let u := 2^e*(2*k+1)
    have p : 0<u := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    have a := Wide.lowXor (2*u-1)
    rw [Nat.sub_add_cancel (by omega : 1≤2*u)] at a
    have b : (2*u-1 ^^^ 2*u)/2=(u-1 ^^^ u) := by
      rw [Nat.xor_div_two,show (2*u-1)/2=u-1 by omega,Nat.mul_div_cancel_left _ (by decide)]
    rw [Nat.pow_succ 2 e,Nat.mul_comm _ 2,Nat.mul_assoc,Nat.pow_succ 2 (e+1)]
    change (2*u-1 ^^^ 2*u)+1=_
    change (u-1 ^^^ u)+1=_ at ih
    omega

theorem value (e k : Nat) : rank (2^e*(2*k+1))=e := by
  rw [rank,Wide.drop,oddShift,Nat.log2_two_pow,Nat.add_sub_cancel]

theorem factor (u : Nat) (g : 0<u) : ∃e k,u=2^e*(2*k+1) := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases d : u%2=1
    · exact ⟨0,u/2,by rw [Nat.pow_zero,Nat.one_mul];omega⟩
    obtain ⟨e,k,h⟩ := ih (u/2) (by omega) (by omega)
    exact ⟨e+1,k,by rw [Nat.pow_succ',Nat.mul_assoc,←h];omega⟩

theorem divides (u : Nat) : 2^(rank u) ∣ u := by
  by_cases n : u=0
  · subst u;exact Nat.dvd_zero _
  obtain ⟨e,k,rfl⟩ := factor u (by omega)
  rw [value]
  exact Nat.dvd_mul_right ..

def length (p : CTS.Program) (e : Nat) := (e/scale (panel p)).log2/7
def rowSize (p : CTS.Program) (n : Nat) := scale (panel p)*2^(6*n)
def first (p : CTS.Program) (h : Word) := rowSize p h.length*mark h
def label (p : CTS.Program) (e : Nat) :=
  let n := length p e
  unpack n (e/rowSize p n)

theorem buffer (p : CTS.Program) (e : Nat) (a : scale (panel p)≤e) :
    scale (panel p)*2^(7*length p e)≤e := by
  have s : 0<scale (panel p) := by unfold scale;omega
  have u : 0<e/scale (panel p) := (Nat.le_div_iff_mul_le s).mpr (by simpa)
  rw [Nat.mul_comm,←Nat.le_div_iff_mul_le s]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by unfold length;omega))
    (Nat.log2_self_le (Nat.ne_of_gt u))

theorem bounds (p : CTS.Program) (h : Word) :
    scale (panel p)*2^(7*h.length)≤first p h ∧
    first p h<scale (panel p)*2^(7*h.length+1) := by
  have s : 0<rowSize p h.length := Nat.mul_pos (by unfold scale;omega) (Nat.two_pow_pos _)
  have d := Serial.markSize h
  rw [show 7*h.length=6*h.length+h.length by omega,Nat.pow_add,
    Nat.add_assoc (6*h.length) h.length,Nat.pow_add,←Nat.mul_assoc,←Nat.mul_assoc]
  exact ⟨Nat.mul_le_mul_left (rowSize p h.length) d.1,Nat.mul_lt_mul_of_pos_left d.2 s⟩

theorem starts (p : CTS.Program) (h : Word) : scale (panel p)≤first p h :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) (bounds p h).1

theorem choose (p : CTS.Program) (h : Word) : label p (first p h)=h := by
  have s : 0<scale (panel p) := by unfold scale;omega
  obtain ⟨lo,hi⟩ := bounds p h
  rw [Nat.mul_comm,←Nat.le_div_iff_mul_le s] at lo
  rw [Nat.mul_comm,←Nat.div_lt_iff_lt_mul s] at hi
  have g := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) lo)
  have a := (Nat.le_log2 g).mpr lo
  have b := (Nat.log2_lt g).mpr hi
  have z : length p (first p h)=h.length := by unfold length;omega
  have y : 0<rowSize p h.length := Nat.mul_pos s (Nat.two_pow_pos _)
  simp only [label,z]
  rw [first,Nat.mul_div_cancel_left _ y,Serial.decode]

end Rule30.TrackPairRead.Control
