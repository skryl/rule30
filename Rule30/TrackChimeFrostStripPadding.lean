import Rule30.TrackChimeFrostPinResult

/-! Whole cycles of zeroes leave the tag configuration unchanged.
They allow a self-delimiting raw frame without knowing a stopping time. -/
namespace Rule30.TrackChime.Frost.Strip
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

def wait (p : CTS.Program) (k : Nat) : Fin p.size := ⟨k%p.size,Nat.mod_lt _ p.positive⟩

theorem clear (p : CTS.Program) (w : Word) (k n : Nat) :
    Halts CTS.next CTS.halted (CTS.Config.mk (wait p k) (Pin.zeros n++w)) ↔
    Halts CTS.next CTS.halted (CTS.Config.mk (wait p (k+n)) w) := by
  induction n generalizing k with
  | zero => simp [Pin.zeros]
  | succ n ih =>
    rw [Nat.add_comm k, Nat.succ_add, show (n+k).succ=k+1+n by omega,←ih]
    have b : CTS.next (CTS.Config.mk (wait p k) (Pin.zeros (n+1)++w)) =
        (CTS.Config.mk (wait p (k+1)) (Pin.zeros n++w)) := by
      simp only [Pin.zeros,List.replicate_succ,List.cons_append,CTS.next,wait,Nat.mod_add_mod]
      rfl
    constructor
    · rintro ⟨j,h⟩
      cases j with
      | zero => simp [iterateSource,CTS.halted,Pin.zeros,List.replicate_succ] at h
      | succ j => rw [iterateSource,b] at h;exact ⟨j,h⟩
    rintro ⟨j,h⟩
    exact ⟨j+1,by rw [iterateSource,b];exact h⟩

variable (p : CTS.Program) (w : Word)

def budget := origin p w+p.size+8
def level := (budget p w).log2+4
def blocks := 2^level p w
def height := level p w+4
def span := 16*blocks p w
def pad := p.size*(2*span p w/p.size+1)
def tape := Pin.zeros (pad p w)++w

theorem budgeted : 8*budget p w≤blocks p w ∧ blocks p w≤16*budget p w := by
  have a : budget p w≠0 := by unfold budget;omega
  have e := Nat.log2_self_le a
  have f := Nat.lt_log2_self (n:=budget p w)
  rw [Nat.pow_succ] at f
  rw [blocks,level,Nat.pow_add]
  omega

theorem size : span p w=2^height p w := by
  rw [span,blocks,height,Nat.pow_add,Nat.mul_comm]

theorem ranges :
    2*span p w≤pad p w ∧ pad p w≤2*span p w+p.size := by
  have a := Nat.mod_add_div (2*span p w) p.size
  have b := Nat.mod_lt (2*span p w) p.positive
  rw [pad,Nat.mul_add,Nat.mul_one]
  omega

theorem width : origin p (tape p w)=origin p w+pad p w := by
  rw [Pin.width,Pin.width p w,tape,List.length_append,Pin.length]
  omega

theorem floor : 2*span p w+15≤origin p (tape p w) := by
  have := ranges p w
  rw [width,Frost.size]
  omega

theorem warm :
    Halts CTS.next CTS.halted (CTS.initial p (tape p w)) ↔
    Halts CTS.next CTS.halted (CTS.initial p w) := by
  have a : wait p 0=⟨0,p.positive⟩ := by apply Fin.ext;exact Nat.zero_mod _
  have b : wait p (pad p w)=wait p 0 := by
    apply Fin.ext
    exact (Nat.mod_eq_zero_of_dvd ⟨_,rfl⟩).trans (Nat.zero_mod _).symm
  have h := clear p w 0 (pad p w)
  rw [Nat.zero_add,b,a] at h
  exact h

end Rule30.TrackChime.Frost.Strip
