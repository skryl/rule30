import Rule30.BobbinLogicTailMirrorCarryGate

/-! Code words for a low-bit conditional call. The same stored code
becomes a block of disappearing threes on the false arm and arbitrary
desired source data on the true arm. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Call
open Drift (Sends)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 28000

def route : Tape := [4,3,1,0,4,1]
def enter : Tape := [4,3,1,1,0,2]
def slot : Tape := [3,1,0,1,2,3]
def leave : Tape := [3,1,0,4,1,4]

def front : Tape := [3,3,0,0,0,0,3,3,3,3,2,2,2,3]
def tail : Tape := [0,3,3,3,3,2,3,0,3,3,3,1,3,2,2,3,0,3,3,3,3,2,2,2,3,0,0,0,0,3,3,3,3,2,3,0,3,3,3,3,2,2,2,2,3,0,0,3,3,3,3,2,2,2,2]

def packet : Digit → Tape
  | ⟨0,_⟩ => [0,0,0,3,3,3,3,2,2,2,2,3,0,0,0,0,3,3,3,3,2,3,0,3,3,3,3,2,3,0,0]
  | ⟨1,_⟩ => [0,3,3,3,3,2,3,0,3,3,3,3,2,2,2,3,0,0,0,0,3,3,3,1,1,1,3,3,0,0,3,3,3,3,2,3,0,0,0,3,3,3,3,2,3,0,0,0,0]
  | ⟨2,_⟩ => [3,3,3,3,2,3,0,0,3,3,3,3,2,3,0,0,0,3,3,3,3,2,2,2,2,3]
  | ⟨3,_⟩ => [0,0,0,3,3,3,3,2,2,2,3,0,0,0,0,3,3,3,3,2,3,0,3,3,3,3,2,2,3,0,0]
  | _ => [0,0,3,3,3,3,2,3,0,0,0]

def cost : Digit → Nat
  | ⟨0,_⟩ => 16
  | ⟨1,_⟩ => 24
  | ⟨2,_⟩ => 11
  | ⟨3,_⟩ => 16
  | _ => 6

def body (v : Tape) := v.flatMap packet
def size (v : Tape) := (v.map cost).sum
def encode (v : Tape) := front++body v++tail
def threes (n : Nat) := List.replicate n (3:Digit)

theorem silent (d : Digit) : send 3 (packet d)=⟨3,threes (cost d)⟩ := by
  decide +revert +kernel

theorem speak (d : Digit) : Sends slot (Suffix.rotate 3 (packet d)) slot [d] := by
  apply Reel.sound
  decide +revert +kernel

theorem add (m n : Nat) : threes (m+n)=threes m++threes n := by
  induction m with
  | zero => simp [threes]
  | succ m ih =>
    have f (k : Nat) : threes (k+1)=3::threes k := by rw [threes,List.replicate_succ];rfl
    rw [Nat.succ_add,f,ih,f];rfl

theorem deadBody (v : Tape) : send 3 (body v)=⟨3,threes (size v)⟩ := by
  induction v with
  | nil => rfl
  | cons d v ih =>
    rw [body,List.flatMap_cons,←body,send.append,silent]
    change pre _ (send 3 _)=_
    rw [ih,show size (d::v)=cost d+size v from rfl,add]
    rfl

theorem dead (v : Tape) : send 1 (encode v)=⟨2,threes (7+size v+26)⟩ := by
  have a : send 1 front=⟨3,threes 7⟩ := by decide +kernel
  have b : send 3 tail=⟨2,threes 26⟩ := by decide +kernel
  rw [encode,send.append,send.append,a]
  change pre (pre _ (send 3 _)).ones (send (pre _ (send 3 _)).write tail)=_
  rw [deadBody]
  change pre _ (send 3 tail)=_
  rw [b,add,add]
  rfl

theorem activeBody (v : Tape) : Sends slot (Suffix.rotate 3 (body v)) slot v := by
  induction v with
  | nil => exact Sends.empty _
  | cons d v ih =>
    rw [body,List.flatMap_cons,←body,Suffix.rotate,List.map_append]
    exact (speak d).join ih

theorem active (v : Tape) : Sends enter (Suffix.rotate 3 (encode v)) leave v := by
  have a : Sends enter (Suffix.rotate 3 front) slot [] := by apply Reel.sound;decide +kernel
  have b : Sends slot (Suffix.rotate 3 tail) leave [] := by apply Reel.sound;decide +kernel
  simpa only [encode,Suffix.rotate,List.map_append,List.append_nil,List.nil_append] using
    (a.join (activeBody v)).join b

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Call
