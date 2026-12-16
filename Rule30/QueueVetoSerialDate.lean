import Rule30.QueueVetoSerialMount

/-! Use an arbitrarily late retry of a moving address. Choose the
copy to meet site 437 modulo 143, keeping the same detector sites
in every stage and the same origin for the moving observer. -/
namespace Rule30.QueueVeto.Serial
open Rotor.Front.Pair.Compass.Queue (Fast.Clock)
open HiddenTile.Ivy.Fifo (Word line)
open Penta.Veil (rank period readAt)
open Penta.Chorus (place deadline Slot mount)
open TagRelay.Apex.Beacon.Long (test count)
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 1800000

def align : Nat → Int → Nat
  | 0,z => ((-z)%143).toNat
  | j+1,z => align j (72*z)

theorem aligned (j : Nat) (z : Int) :
    align j z<143 ∧ (z+↑(2^j*align j z:Nat))%143=0 := by
  induction j generalizing z with
  | zero => rw [align,Nat.pow_zero,Nat.one_mul];omega
  | succ j ih =>
    have h := ih (72*z)
    rw [align,Nat.pow_succ,Nat.mul_right_comm,Int.natCast_mul]
    omega

def offset (a : Int) (L : Nat) := (-a).toNat+L+1000

def copies (a : Int) (L k u : Nat) := offset a L+
  align (3*k+7) (a+1+↑(32*(u+period k*offset a L):Nat)-437)

def retry (a : Int) (L k u : Nat) := u+period k*copies a L k u
def start (a : Int) (L k u : Nat) := 32*retry a L k u
def heightAt (a : Int) (L k u : Nat) := ((a+1+↑(start a L k u)-437)/143).toNat

variable (a : Int) (L k u : Nat)

theorem large : offset a L≤retry a L k u := by
  have g := Nat.le_mul_of_pos_left (copies a L k u) (Penta.Veil.large k)
  unfold retry
  have h : offset a L≤copies a L k u := Nat.le_add_right ..
  omega

theorem later : L<start a L k u ∧ u<retry a L k u := by
  have b := large a L k u
  have g := Nat.le_mul_of_pos_left (copies a L k u) (Penta.Veil.large k)
  have c : offset a L≤copies a L k u := Nat.le_add_right ..
  unfold start retry offset at *
  omega

theorem fits :
    1≤heightAt a L k u ∧ cut (start a L k u) (heightAt a L k u)=a := by
  have h := (aligned (3*k+7) (a+1+↑(32*(u+period k*offset a L):Nat)-437)).2
  have f : 32*period k=2^(3*k+7) := by
    rw [Rekey.scale,show 3*k+7=5+(3*k+2) by omega,Nat.pow_add 2 5]
  have e : (a+1+↑(start a L k u)-437)%143=0 := by
    rw [start,retry,copies,Nat.mul_add (period k),←Nat.add_assoc,Nat.mul_add 32,
      ←Nat.mul_assoc 32 (period k),f,Int.natCast_add]
    omega
  have z := large a L k u
  unfold offset at z
  unfold cut
  rw [height]
  unfold heightAt
  unfold start at *
  omega

theorem previous (c : Fast.Clock) (k u n : Nat) :
    c.row (u+period k*n) (c.tap (rank k))=c.row u (c.tap (rank k)) := by
  have z : period k=2^(rank k)*2 := by rw [Penta.Veil.scale,period];omega
  rw [z,Nat.mul_assoc,c.stride]
  simp

end Rule30.QueueVeto.Serial
