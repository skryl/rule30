import Rule30.TrackLyricWestProbeOpposite

/-! Space the observations so far apart that not a single cell from
a previous observation needs to be retained. The measured support rank
has a leading run of k ones and at least one separator zero. Two binary
roundings recover the ordinary rank. -/
namespace Rule30.TrackLyric.West.Probe.Stretch
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 1400

def shift (k n : Nat) := (2^k-1)*8^(n+1)
def stamp (p : CTS.Program) (k n t : Nat) := t+period p*shift k n
def date (p : CTS.Program) (w : Word) (k t : Nat) := stamp p k (Empty.tailAt p w k) t
def up (x : Nat) := 2^(x.log2+1)
def peel (x : Nat) := up (up x-x)-(up x-x)

variable {k n m x h t e : Nat} {p : CTS.Program} {w : Word}

theorem rounding (a : 2^e≤x) (b : x<2^(e+1)) : up x=2^(e+1) := by
  have d := Nat.two_pow_pos e
  have g : x≠0 := by omega
  have l := (Nat.le_log2 g).mpr a
  have r := (Nat.log2_lt g).mpr b
  rw [up,show x.log2=e by omega]

theorem decode (l : 0<k) (a : 0<h) (b : h≤2*8^n) : peel (h+shift k n)=h := by
  let i := 3*n+2
  have pow : 2^i=4*8^n := by rw [show i=2+3*n by unfold i;omega,Nat.pow_add,Nat.pow_mul]
  have d : 2^(i+1)=8^(n+1) := by rw [Nat.pow_succ,pow,Nat.pow_succ 8];omega
  have e : shift k n+8^(n+1)=2^(i+k+1) := by
    rw [show i+k+1=k+(i+1) by omega,Nat.pow_add 2 k,d,shift,←Nat.succ_mul,
      show Nat.succ (2^k-1)=2^k by have := Nat.two_pow_pos k;omega]
  have y := Nat.pow_le_pow_right (by decide : 0<2) (show i+1≤i+k by omega)
  rw [d] at y
  have c := Nat.two_pow_pos i
  have f : h+shift k n<2^(i+k+1) := by rw [←e,←d,Nat.pow_succ];omega
  have z : 2^(i+k)≤h+shift k n := by rw [Nat.pow_succ] at e;omega
  rw [peel,rounding z f,←e,show shift k n+8^(n+1)-(h+shift k n)=8^(n+1)-h by omega]
  have r : 2^i≤8^(n+1)-h := by rw [←d,Nat.pow_succ 2 i];omega
  have g : 8^(n+1)-h<2^(i+1) := by rw [d];omega
  rw [rounding r g,d]
  omega

theorem rank (a : 0<k) (l : large p w k) :
    let h := Queue.body w+1+scale k (line p w k)
    peel (h+shift k (Empty.tailAt p w k))=h := by
  have b := West.size w
  have e : 8^w.length≤8^(Empty.tailAt p w k) :=
    Nat.pow_le_pow_right (by decide) (by unfold large at l;omega)
  have c : scale k (line p w k)≤8^(Empty.tailAt p w k) := ceiling ..
  exact decode a (by omega) (by omega)

theorem rise (k : Nat) (l : n≤m) :
    2*shift k n+8^(n+1)≤shift (k+1) m := by
  have d := Nat.two_pow_pos k
  rw [shift,shift,←Nat.mul_assoc,←Nat.succ_mul,Nat.pow_succ 2 k]
  apply Nat.mul_le_mul _ (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ l))
  omega

theorem spanBound (o : opening p w k t) (l : large p w k) :
    period p*8^(Empty.tailAt p w k)<2*t := by
  obtain ⟨r,_⟩ := inside o l
  rw [units,radius,←Nat.mul_assoc] at *
  have a := Nat.mul_pos (nonzero p) (Nat.pow_pos (n:=Empty.tailAt p w k) (by decide : 0<8))
  rw [Nat.mul_assoc 16,Nat.mul_assoc 9] at *
  omega

theorem overhead (o : opening p w k t) (l : large p w k) :
    date p w k t≤16*2^k*t ∧ period p*(2^k)^3<2*t := by
  have g := spanBound o l
  have a := Nat.mul_lt_mul_of_pos_left g (Nat.two_pow_pos k)
  have y := Roll.passed o
  have e := Nat.mul_le_mul_left (period p)
    (Nat.pow_le_pow_right (by decide : 0<8) (show k≤Empty.tailAt p w k from Nat.le_add_right ..))
  refine ⟨?_,?_⟩
  · let n := Empty.tailAt p w k
    have b : shift k n+8^(n+1)=2^k*8^(n+1) := by
      rw [shift,←Nat.succ_mul,show Nat.succ (2^k-1)=2^k by have := Nat.two_pow_pos k;omega]
    have c := congrArg (period p*·) b
    simp only [Nat.mul_add,Nat.pow_succ 8 n,Nat.mul_left_comm (period p) (2^k),
      ←Nat.mul_assoc (period p) (8^n),←Nat.mul_assoc (2^k) (period p*8^n)] at c
    rw [Nat.mul_left_comm _ 2] at a
    rw [date,stamp,Nat.mul_assoc 16]
    unfold n at c
    omega
  rw [←Nat.pow_mul,Nat.mul_comm k 3,Nat.pow_mul,show (2:Nat)^3=8 by rfl]
  omega

end Rule30.TrackLyric.West.Probe.Stretch
