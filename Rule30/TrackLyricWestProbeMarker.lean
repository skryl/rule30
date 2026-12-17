import Rule30.TrackLyricWestProbeEqual

/-! The empty status at a visit is a regular prefix test on a
single physical measurement. Read the binary depth of the last
nonblank diagonal pair. Skip its leading ones and inspect the third
bit, including the first zero. No panel constant enters this test. -/
namespace Rule30.TrackLyric.West.Probe.Stretch
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 1500

def exponent (p : CTS.Program) := (Queue.data p).length+2-3+4
def high (v : List Pair) :=
  (prepare (fun i => v[i]?.getD blank) (v.length-1)).high
def cut (H : Nat) := (up H-H).log2-2
def first (H : Nat) := H/2^(cut H)
def mark (v : List Pair) := first (high v)%2=1

variable {H j k n h r s t : Nat} {w v : Word} {p : CTS.Program}

theorem dyadic (p : CTS.Program) : period p=2*2^exponent p ∧ 1<2^exponent p := by
  let n := (Queue.data p).length+2-3
  change 2*2^n*2^4=2*2^(n+4) ∧ 1<2^(n+4)
  rw [Nat.pow_add,Nat.mul_assoc]
  have := Nat.two_pow_pos n
  rw [show (2:Nat)^4=16 by rfl]
  omega

theorem lead (a : 0<k) (b0 : 0<r) (y : r<2*2^j)
    (e : H=(2^k-1)*2^(j+3)+r) :
    cut H=j ∧ first H=8*(2^k-1)+r/2^j := by
  let d := j+2
  have u : 2^(d+1)=2^(j+3) := rfl
  have b : 2^d=2^j*4 := by rw [show d=j+2 from rfl,Nat.pow_add]
  have c := Nat.two_pow_pos j
  have z : (2^k-1)*2^(j+3)+2^(j+3)=2^(d+k+1) := by
    rw [show d+k+1=k+(d+1) by omega,Nat.pow_add 2 k,u,←Nat.succ_mul,
      show Nat.succ (2^k-1)=2^k by have := Nat.two_pow_pos k;omega]
  have r8 : 2^(j+3)=2^j*8 := by rw [Nat.pow_add]
  have g := Nat.pow_le_pow_right (by decide : 0<2) (show d+1≤d+k by omega)
  rw [u] at g
  have l : 2^(d+k)≤H := by rw [Nat.pow_succ 2 (d+k)] at z;omega
  have m : H<2^(d+k+1) := by omega
  have v : up H-H=2^(j+3)-r := by rw [rounding l m];omega
  have o : up H-H≠0 := by omega
  have lo := (Nat.le_log2 o).mpr (show 2^d≤up H-H by omega)
  have hi := (Nat.log2_lt o).mpr (show up H-H<2^(d+1) by rw [u];omega)
  have q : cut H=j := by unfold cut;unfold d at lo hi;omega
  refine ⟨q,?_⟩
  rw [first,q,e,r8,show (2^k-1)*(2^j*8)=2^j*(8*(2^k-1)) by ac_rfl,
    Nat.add_comm,Nat.add_mul_div_left _ _ c,Nat.add_comm]

theorem band (l : large p w k) :
    let n := Empty.tailAt p w k
    let h := Queue.body w+1+scale k (line p w k)
    h<2*8^n ∧ (8^n≤h ↔ line p w k=[]) := by
  let n := Empty.tailAt p w k
  have g : 512*8^w.length≤8^n := by
    have f := Nat.pow_le_pow_right (by decide : 0<8) l
    rw [Nat.pow_add 8 w.length 3,Nat.mul_comm,show (8:Nat)^3=512 by rfl] at f
    exact f
  have u := West.size w
  have a := Nat.pow_pos (n:=w.length) (by decide : 0<8)
  have b : scale k (line p w k)≤8^n := ceiling ..
  dsimp only
  change _<2*8^n ∧ (8^n≤_ ↔ _)
  refine ⟨by omega,?_⟩
  cases c : line p w k with
  | nil =>
    have z : n=k := by unfold n;rw [Empty.tailAt,c];rfl
    rw [z,scale,Queue.body,Nat.zero_add,Nat.mul_one]
    simp
  | cons d v =>
    have h := Nat.mul_le_mul_left (8^k) (upper d v)
    rw [Nat.mul_left_comm _ 7,←Nat.pow_add,←scale] at h
    have m : 8^n=8^(k+v.length)*8 := by
      unfold n;rw [Empty.tailAt,c,List.length_cons,←Nat.add_assoc,Nat.pow_succ]
    exact iff_of_false (by omega) (by simp)

end Rule30.TrackLyric.West.Probe.Stretch
