import Rule30.TrackSyncResult

/-! Select either legal Track input after the schedule is fixed.
Both choices use the same left and right input contexts. -/
namespace Rule30.TrackReturn
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal hiding start
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track hiding address
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500
open TrackSync (Good payload table size index address pin start duration)


structure Batch (h : Nat) where
  left : Word
  right : Word
  length : left.length=2^h*2
  allowed : ∀b,Good h (left++b::right) b

variable {h : Nat} (v : Batch h)

def Batch.word (b : Bool) := v.left++b::v.right
def Batch.epoch (b : Bool) := start (v.word b)

def bit (h : Nat) := 24*(2^h*2)+1
def jump (h : Nat) := 2^bit h*7
def depth (h : Nat) := pin h-bit h

theorem depth_eq (h : Nat) : depth h+bit h=pin h := by
  have a := TrackSync.count h
  unfold size at a
  unfold depth bit pin address
  have := Nat.two_pow_pos h
  omega

theorem span (h : Nat) : 2^depth h*jump h=2^pin h*7 := by
  rw [jump,←Nat.mul_assoc,←Nat.pow_add,depth_eq]

theorem slot (z : Word) :
    Queue.body (Weave.input (true::z))=Queue.body (Weave.input (false::z))+14 := by
  simp only [Weave.input,List.flatMap_cons,Queue.append]
  generalize z.flatMap Weave.letter=u
  rw [show (Weave.letter true).length=8 by rfl,show (Weave.letter false).length=8 by rfl,
    show Queue.body (Weave.letter true)=Queue.body (Weave.letter false)+14 by decide]
  omega

theorem Batch.step : v.epoch true=v.epoch false+jump h := by
  rw [epoch,epoch,word,word,start,start,Queue.formula,Queue.formula,Nat.pow_zero,
    Nat.one_mul,Nat.one_mul]
  have a (b : Bool) : Weave.input (v.left++b::v.right)=
      Weave.input v.left ++ Weave.input (b::v.right) := List.flatMap_append ..
  rw [a,a,Queue.append,Queue.append,slot,Nat.mul_add,Weave.length,v.length,jump,
    bit,Nat.pow_succ,show 3*(8*(2^h*2))=24*(2^h*2) by omega]
  omega

def empty (h : Nat) : Batch h where
  left := List.replicate (2^h*2) false
  right := List.replicate (2^h*3-1) false
  length := List.length_replicate
  allowed b := by
    have z := Nat.two_pow_pos h
    apply TrackSync.accepted
    · rw [List.length_append,List.length_cons,List.length_replicate,List.length_replicate,size];omega
    · rw [List.getElem?_append_left (by rw [List.length_replicate];omega),
        List.getElem?_replicate,if_pos (by omega)]
    · rw [List.getElem?_append_right (by rw [List.length_replicate];omega),List.length_replicate,Nat.sub_self]
      rfl
    rw [List.getElem?_append_right (by rw [List.length_replicate];omega),List.length_replicate,
      show 2^h*4-2^h*2=(2^h*2-1)+1 by omega,List.getElem?_cons_succ,
      List.getElem?_replicate,if_pos (by omega)]

end Rule30.TrackReturn
