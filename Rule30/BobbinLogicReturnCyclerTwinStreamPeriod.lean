import Rule30.BobbinLogicReturnCyclerTwinStreamShadow

/-! Repeating one address gives an eventual period of the binary
decisions. There is no claim of periodicity for the full bank. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch.Store
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

def warm (a : Digit) := if a=0 then 1 else 3
def period (a : Digit) := if a=0 then 16 else 18

def spin (a : Digit) : Nat → Residues → Residues
  | 0,s => s
  | n+1,s => spin a n (transit a s)

theorem cycle (a : Digit) (s : Residues) :
    spin a (warm a+period a) s=spin a (warm a) s := by
  rcases s with ⟨p,q⟩
  decide +revert +kernel

theorem spinAdd (a : Digit) (n m : Nat) (s : Residues) :
    spin a (n+m) s=spin a m (spin a n s) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add,spin]
  | succ n ih => rw [Nat.succ_add,spin,ih];rfl

theorem split (a : Digit) (n m : Nat) (s : Residues) :
    traceBits s (List.replicate (n+m) a)=
      traceBits s (List.replicate n a)++traceBits (spin a n s) (List.replicate m a) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add,spin];rfl
  | succ n ih =>
    rw [Nat.succ_add,List.replicate_succ,traceBits,ih,List.replicate_succ,traceBits,spin]
    rfl

theorem tail (a : Digit) (n m : Nat) (v : Word) :
    (bits v (List.replicate (n+m) a)).drop n=
      traceBits (spin a n (shadow v)) (List.replicate m a) := by
  have h : (traceBits (shadow v) (List.replicate n a)).length=n := by
    rw [←finite,bitsLen,List.length_replicate]
  rw [finite,split]
  conv => lhs;arg 1;rw [←h]
  rw [List.drop_left]

theorem periodic (a : Digit) (v : Word) (k m : Nat) :
    let n := warm a+k
    (bits v (List.replicate (n+period a+m) a)).drop (n+period a)=
      (bits v (List.replicate (n+m) a)).drop n := by
  dsimp only
  rw [tail,tail,show warm a+k+period a=warm a+period a+k by omega,
    spinAdd,cycle,←spinAdd]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch.Store
