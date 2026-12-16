import Rule30.MovingReelSparkCausal
import Rule30.DoubleRelayBobbinTrackShape
import Rule30.DoubleRelayBobbinTrackZero

/-!
A sparse register in an exponentially wide Track word. Only the
position of three ones varies. Ordinary two-turn sweeps consume one
request by quartering the guards and moving or erasing the marker.
-/
namespace Rule30.MovingReel.Sand
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track (machine thin emit)
open DoubleRelay.Bobbin.Weave (State)

def payload : Word := [false,false,true,true,false,true,false,false]
def device := machine payload
def blank (n : Nat) := List.replicate n false
def tile (a : Bool) : Word := if a then payload++[false] else false::payload
def frame (l r : Nat) (a : Bool) : Word := blank l++tile a++blank r

def west : Word → Nat
  | [] => 1
  | b::u => 4*west u-2*b.toNat

def east : Word → Nat
  | [] => 8
  | b::u => 4*east u+2*b.toNat

def tape (u : Word) (a : Bool) := frame (west u) (east u) a
def state (u : Word) (a : Bool) : State := (false,tape u a)
def lane (w : Word) := thin (thin w).tail
def picked (a b : Bool) := if b then [false,!a,false] else [a,!a]
def port (u : Word) := west u+2

theorem positive (u : Word) : 0<west u := by
  induction u with
  | nil => decide
  | cons b u ih => rw [west];cases b <;> simp [Bool.toNat] <;> omega

theorem guards (u : Word) : west u+east u=9*4^u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [west,east,List.length_cons,Nat.pow_succ,←Nat.mul_assoc,←ih]
    have := positive u
    cases b <;> simp [Bool.toNat] <;> omega

theorem width (u : Word) (a : Bool) : (tape u a).length=9+9*4^u.length := by
  rw [tape,frame,List.length_append,List.length_append,blank,blank,
    List.length_replicate,List.length_replicate,show (tile a).length=9 by cases a <;> rfl]
  have := guards u
  omega

theorem mark (u : Word) (a : Bool) : (tape u a)[port u]?=some a := by
  rw [tape,frame,List.append_assoc,port,List.getElem?_append_right
    (by simp [blank]),blank,blank,List.length_replicate,Nat.add_sub_cancel_left]
  cases a <;> rfl

theorem two (w : Word) (l : w.length%4=1) :
    device.state (false,w) 2=(false,(lane w).flatMap (emit payload)) := by
  rw [device,DoubleRelay.Bobbin.Weave.Machine.state,DoubleRelay.Bobbin.Weave.Machine.state,
    DoubleRelay.Bobbin.Weave.Machine.state,DoubleRelay.Bobbin.Track.halve,
    show w.length%2=1 by omega]
  change (machine payload).turn (true,thin w)=_
  rw [DoubleRelay.Bobbin.Track.substitute,DoubleRelay.Bobbin.Track.thin_length,
    show (w.length+1)/2%2=1 by omega];rfl

theorem four (a b c d : Bool) (u : Word) : lane (a::b::c::d::u)=c::lane u := by
  match u with
  | [] => rfl
  | [_] => rfl
  | _::_::_ => rfl

theorem head (n : Nat) (u : Word) : lane (blank (4*n)++u)=blank n++lane u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    change lane (false::false::false::false::(blank (4*n)++u))=false::(blank n++lane u)
    rw [four,ih]

theorem last (a : Bool) (n : Nat) : lane (a::blank (4*n))=blank n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    change lane (a::false::false::false::false::blank (4*n))=false::blank n
    rw [four,ih]

end Rule30.MovingReel.Sand
