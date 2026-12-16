import Rule30.MarchVaultResult

namespace Rule30.MovingReel.March.Vault
open Center.Reverse (word)
open ForwardLoom.Braid (view)
open Drive (Command Good Program West boot rest)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 3000000

/-! A single data-independent command drives the held answer into one
of two certified interfaces with the periodic flank. -/

def release : Command := ⟨0x3543e54,0x4a6,0x38102⟩

def target (b : Bool) : Nat := if b then 0x17b2 else 0x1c9a

theorem deliver : ∀b, Good release (stored b) (target b) := by decide +kernel

def loadout (m : Nat) := List.replicate m retain ++ [release]

def controller (n m : Nat) (f : Fin 16) := prep n f (loadout m)
def source (n m : Nat) (f : Fin 16) (x y : Bool) := install (controller n m f) x y

def count (n m : Nat) := n+2+m+1

theorem launch (n m : Nat) (f : Fin 16) (x y : Bool) :
    At (source n m f x y) (controller n m f) (count n m) (target (eval f x y)) := by
  have k := computed n f (loadout m) x y
  have g := k.park m (fun i l => by
    rw [next,loadout,List.getElem?_append_left (by simp [l]),List.getElem?_replicate,if_pos l])
  exact g.go (by
    rw [next,loadout,List.getElem?_append_right (by simp),List.length_replicate,Nat.sub_self]
    rfl) (deliver _)

end Rule30.MovingReel.March.Vault
