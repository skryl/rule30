import Rule30.DoubleRelayBobbinTrackRetrySparseRun

/-! Before the end of the original word there is no need to know
its width. Carry a symbolic elapsed time with the contribution from
appends left unshifted. That term is invisible at all earlier reads.
At the end, specialize the width once and use the same sample pair. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Diagonal (Column column)
set_option Elab.async false

structure Credit where
  base : Nat
  extension : Nat
  extra : Nat
  deriving DecidableEq, Repr

variable (p : CTS.Program)
local notation "Q" => Queue.panel p

def specialize (w : Nat) (f : Credit) : Reader.Cursor :=
  ⟨f.base+(Q).P*(2^(3*w)*f.extension),3*w+f.extra⟩

def charge (j : Nat) (f : Credit) (b : Bool) : Credit :=
  let payload := Reader.payload (Reader.register p) j (some b)
  ⟨f.base+(Q).P*Reader.stride j (some b), f.extension+2^f.extra*payload,
    f.extra+Reader.width payload⟩

theorem charged (w j : Nat) (f : Credit) (b : Bool) :
    specialize p w (charge p j f b)=
      Reader.move Q (Reader.register p) j (specialize p w f) (some b) := by
  simp only [specialize,charge,Reader.move,Option.isNone,Bool.false_eq_true,if_false,
    Nat.mul_add,Nat.pow_add,Nat.mul_assoc]
  congr 1
  · ac_rfl
  omega

theorem early {n m : Nat} (h : n<m) (f : Credit) :
    phase (3*n) ((specialize p m f).nominal/(Q).P)=phase (3*n) (f.base/(Q).P) := by
  simp only [specialize,phase]
  rw [Nat.add_mul_div_left _ _ (show 0<(Q).P from (Q).e.positive (Q).i)]
  have z : 2^(3*m)*f.extension=2^(3*n+3)*(2^(3*m-(3*n+3))*f.extension) := by
    rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le (by omega)]
  rw [z,Nat.add_mul_mod_self_left]

theorem invisible {n m : Nat} (h : n<m) (g : Nat) (C : Column) (f : Credit) :
    atSite p g C (3*n) (specialize p m f).nominal=atSite p g C (3*n) f.base := by
  simp only [atSite,inspect,early p h]

def actual (w : Word) (n : Nat) : Reader.Cursor :=
  ⟨elapsed p w n,Queue.limit (3*n) (tape p w n)⟩

theorem advance (w : Word) (n : Nat) :
    Reader.move Q (Reader.register p) (3*n) (actual p w n) (tape p w n).head?=
      actual p w (n+1) := by
  rw [actual,actual,Reader.moved,Nat.mul_succ 3 n,elapsed,tape_next]

def Live (w : Word) (n : Nat) (f : Credit) :=
  n≤w.length ∧ specialize p w.length f=actual p w n ∧
  Queue.launch 0 w+f.base/(Q).P=Queue.launch (3*n) (w.drop n)

theorem start (w : Word) : Live p w 0 ⟨0,0,0⟩ := by
  simp [Live,specialize,actual,Queue.limit,tape,elapsed,iterateSource,CTS.initial]

variable (w : Word)
local notation "X" => Encoding.row (Queue.code p) w
local notation "F" g => column (seat g X)

theorem original {n : Nat} {f : Credit} (h : Live p w n f) (g : Nat) :
    atSite p g (F g) (3*n) f.base=(w.drop n).head? := by
  rw [Queue.encoded,Queue.install,Queue.Panel.deck]
  exact atSite_correct p g h.2.2

theorem still_live {n : Nat} {f : Credit} (h : Live p w n f) (g : Nat)
    {b : Bool} (z : atSite p g (F g) (3*n) f.base=some b) :
    (tape p w n).head?=some b ∧ Live p w (n+1) (charge p (3*n) f b) := by
  have a : (w.drop n).head?=some b := (original p w h g).symm.trans z
  have k : n<w.length := by
    by_cases m : n<w.length
    · exact m
    rw [List.drop_eq_nil_of_le (by omega : w.length≤n)] at a
    contradiction
  have v := invisible p k g (F g) f
  rw [h.2.1,actual] at v
  have j := ((current p g w n).symm.trans v).trans z
  refine ⟨j,k,?_,?_⟩
  · rw [charged,h.2.1,←j,advance]
  simp only [charge]
  rw [Nat.add_mul_div_left _ _ (show 0<(Q).P from (Q).e.positive (Q).i),
    ←Nat.add_assoc,h.2.2,←a,Reader.stride_eq,crossed,←List.tail_drop,Nat.mul_succ 3 n]

end Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse
