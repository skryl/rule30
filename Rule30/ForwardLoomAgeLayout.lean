import Rule30.ForwardLoomAgeDirect

/-! Closed arithmetic timing. Add independent weights for
chronological length, middle D position and leading frame. -/
namespace Rule30.ForwardLoom.Weights
open SparseTag (Bits program target Reaches)
open SparseTag.Duel (raw plan size address arm leftCount rightCount flag)
open Rotor.Front.Pair.Compass.Queue (launch)
open Duel (Layout)

def base (N : Nat) := outputBase N-inputBase N
def middle (N m : Nat) := outputShift N m+inputShift m
def lead (N : Nat) (b : Bool) := outputBit N b-inputBit b
def strobes (N m : Nat) (b : Bool) := base N+middle N m+lead N b

theorem ordered (N : Nat) (h : 28≤N) (b : Bool) :
    inputBase N≤outputBase N ∧ inputBit b≤outputBit N b := by
  have a : 2^(3*N)≤2^(address N) := Nat.pow_le_pow_right (by decide) (by dsimp [address];omega)
  constructor
  · exact Nat.le_trans (below N h) (Nat.le_trans a (Nat.le_mul_of_pos_right _ (by omega)))
  cases b
  · exact Nat.zero_le _
  have c : 2^32≤2^(3*N) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.le_trans (by decide : 2147483632≤2^32)
    (Nat.le_trans c (Nat.le_trans a (Nat.le_mul_of_pos_right _ (by decide : 0<2))))

theorem age (m n : Nat) (b : Bool) :
    strobes (size m n) m b=(plan m n b).age := by
  obtain ⟨u,v⟩ := ordered (size m n) (by dsimp [size];omega) b
  have a := initial m n b
  change strobes _ m b=launch (address (size m n)) (SparseTag.Duel.payload m n b)-launch 0 (raw m n b)
  rw [future,strobes,base,middle,lead]
  omega

def prepare (w : Bits) : Layout program where
  east := arm w.length (leftCount w)
  west := arm w.length (rightCount w)
  age := strobes w.length (leftCount w) (flag w)
  address := address w.length

def code := Layout.directCode prepare

variable (m n : Nat) (b : Bool)

theorem same : prepare (raw m n b)=plan m n b := by
  rw [prepare,SparseTag.Duel.length,SparseTag.Duel.leftValue,SparseTag.Duel.rightValue,
    SparseTag.Duel.flagValue,age]
  rfl

theorem installed : code.row (raw m n b)=SparseTag.Duel.start m n b := by
  rw [code,Layout.sameCode,Layout.encoded,same,SparseTag.Duel.installed]

theorem exact :
    Rotor.Front.Pair.Compass.Queue.Flare.Prefix.alarm.eventually (code.row (raw m n b)) ↔
      Reaches (CTS.initial program (raw m n b)) := by
  rw [installed,SparseTag.Duel.exact]

theorem initialized :
    SparseTag.Duel.simulation.Rel (CTS.initial program (raw m n b)) (code.row (raw m n b)) := by
  rw [installed];exact SparseTag.Duel.initialized _ _ _

theorem nonregular :
    ¬Rotor.Front.Pair.Compass.Ring.Peak.Color.regular (fun w =>
      Rotor.Front.Pair.Compass.Queue.Flare.Prefix.alarm.eventually (code.row w)) := by
  apply SparseTag.Duel.notRegular
  intro m n
  rw [exact,SparseTag.Duel.source]
  simp

end Rule30.ForwardLoom.Weights
