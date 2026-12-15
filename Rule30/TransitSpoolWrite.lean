import Rule30.TransitSpoolPort

/-!
The higher receiver bit is initially arbitrary. At every chosen
contact it returns to its initial value and immediately toggles.
The second receiver bit has an independent program choice on the
low branch. Prior contacts are undisturbed.
-/
namespace Rule30.Transit.Spool
open Instruction (decode read Op)
open Ruler (frame)
open HeadRelay (slot delay)

def before (m p i : Nat) := decode (page m p) (-2) (delay m i)

variable {m i u : Nat}

theorem restored (a : i<m) (p : Nat) : (before m p i).a=false := by
  have z : delay m 0=0 := HeadRelay.start _
  have h := (port (Nat.lt_of_le_of_lt (Nat.zero_le _) a) p).1
  rw [z,Ruler.origin] at h
  have q := congrArg Instruction.Block.a
    (Instruction.execute (page m p) (-2) (delay m i))
  change frame _ _ (-1)=(page m p (-1) ^^ (before m p i).a) at q
  rw [(port a p).1,h,Bool.false_xor] at q
  exact q.symm

theorem write (a : i<m) (p : Nat) :
    op m p i=⟨true,(before m p i).b ^^ frame (page m p) (delay m i) 0,!(before m p i).c⟩ := by
  change (before m p i).extend (frame _ _ 0) (frame _ _ 1)=_
  rw [Op.extend,restored a,(port a p).2]
  simp

theorem written (a : i<m) (p : Nat) : (op m p i).a=true := by rw [write a]

theorem vary (a : i<m) (p : Nat) :
    (op m (p+jump m i) i).b= !(op m p i).b ∧
    (op m (p+jump m i) i).c=(op m p i).c := by
  have e : before m (p+jump m i) i=before m p i :=
    decode.local (fun j _ l => earlier a _ _ (by omega))
  rw [write a,write a,e,choice a]
  simp

theorem previous (h : u<i) (a : i<m) (p : Nat) :
    op m (p+jump m i) u=op m p u := by
  have := HeadRelay.later h a
  apply decode.local
  intro j _ l
  exact earlier a _ _ (by unfold time at l;omega)

end Rule30.Transit.Spool
