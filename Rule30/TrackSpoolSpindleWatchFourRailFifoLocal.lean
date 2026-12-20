import Rule30.TrackSpoolSpindleWatchFourRailFifo

/-!
Directed identifications and transpositions of all seven queue
values. The little-endian tables store fifteen three-bit gate
indices per ordered pair. The sixth gate pads short scripts.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo
open Ruler (frame)
open StripPlan (Part)
set_option maxHeartbeats 45000000
set_option maxRecDepth 34000
set_option Elab.async false

def execute (u : List Gate) (q : Q) := u.foldl (fun s p => action p s) q
theorem execute_append (u v : List Gate) (q : Q) :
    execute (u++v) q=execute v (execute u q) := List.foldl_append

def swapTable : Nat := 0x16db6db6db6db5b2c36c321dadb61861b42d6586d864376db6db6db6ab6db6d6586cdb6db6b65b46d6cb0db0c876db6db6db6db6db6d2db2d5b6db6b6cb46d6c30db0cb16db6dad961ab6db43658685adb61861b42db6db4b6cb56db6db6db6db6db6db6db4da5b2190c362db6db586cb36db690c3658b5961b6190ddb6db6b6cb46db6db6db6d36db6db6db6db5b2190c3645b6db6961b2edb6d0c365916db6db6db6ab5b0c36c32c5a5b2190c362d6c86430d916db6db6db6db6db6d6c368db6db6b2cb66db6db5961b36db6dad961ab6db6d61b2cdb6db6961b2edb6db5b0da36db6db6db6db6db6db6d445b6db6b65b46db6d0d961a16db690c3658b6db430d9645b6db6b2cb66db6db6db5116db6db6db6d
def mergeTable : Nat := 0x16db6db6db6db5b2c36cc61dac35186c86ad2c38d961b75b0cb51b0cbb6db6d6db8ddb6da1b8db62d65871b2c376db6db6db6db6b21b51b21da586d46c36ed6c38d961b56db6dadb6e3b6db436db8c5a1b21a8c366d6cb0da8d876db6db6db6d6196446c32dda5b21a8c362db6db5c6db76db686dc6d8b5961b6630dd2c36446c36eb0cb51b0cb76db6db6db6db5b0db3186d5b6db6b6e36edb6d0e36db0d865911b0cbb586c86a30d5ac36cc61b66d2c36cc61b76db6db6db6db6db6d6e36ddb6da1b6e362db6da5962376db6d659623b6db6b11b2cdb6db4b11b2edb6da5b11b56db6db6db6db6db6db6d105b6d21b11b42db6865962316db48623658b6da188d9645b6d21962362db6db6db6d96db6db6db6d

def decode : Nat → Nat → List Gate
  | 0,_ => []
  | n+1,k => ⟨k%8%6,Nat.mod_lt _ (by decide)⟩::decode n (k/8)
def swap (a b : Q) := decode 15 (swapTable >>> (45*(7*a.val+b.val)))
def merge (a b : Q) := decode 15 (mergeTable >>> (45*(7*a.val+b.val)))
def exchange (a b i : Q) := if i=a then b else if i=b then a else i

theorem swap_correct : ∀a b i,execute (swap a b) i=exchange a b i := by
  decide +kernel
theorem merge_correct : ∀a b i,execute (merge a b) i=(if i=a then b else i) := by
  decide +kernel
theorem exchange_twice : ∀a b i,exchange a b (exchange a b i)=i := by
  decide +kernel

end Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo
