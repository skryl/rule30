import Rule30.TwoCM
import Rule30.DoubleRelayBobbinTrackPostReader

/-! A computable schedule with an explicit cofinal subsequence for every CM2 program, program counter and counter pair. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Reader
open Rotor.Front.Pair.Compass.Queue hiding pause
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Ivy hiding gap
open ForwardLoom.Spur
open Walker (Hands)
set_option Elab.async false
set_option maxHeartbeats 1600000

namespace Jobs
open Two.CM (Table State Op)
abbrev Job := Table × State

def key : Nat → Nat → Nat
  | 0,y => 2*y+1
  | x+1,y => 2*key x y

def splitAux : Nat → Nat → Nat × Nat
  | 0,_ => (0,0)
  | f+1,n => if n%2=1 then (0,n/2)
      else let (a,b) := splitAux f (n/2); (a+1,b)

def split (n : Nat) := splitAux n n

theorem size (x y : Nat) : x+y<key x y := by
  induction x with
  | zero => rw [key];omega
  | succ x ih => rw [key];omega

theorem undo (x y f : Nat) (g : x<f) : splitAux f (key x y)=(x,y) := by
  induction x generalizing f with
  | zero =>
    cases f with
    | zero => omega
    | succ f => rw [key,splitAux,if_pos (by omega),show (2*y+1)/2=y by omega]
  | succ x ih =>
    cases f with
    | zero => omega
    | succ f =>
      rw [key,splitAux,if_neg (by omega),show 2*key x y/2=key x y by omega,ih _ (by omega)]

theorem inverse (x y : Nat) : split (key x y)=(x,y) :=
  undo _ _ _ (by have := size x y;omega)

def instruction : Op → Nat
  | .incX => 0
  | .incY => 1
  | .decX j => 2*j+2
  | .decY j => 2*j+3

def decode (n : Nat) : Op :=
  if n=0 then .incX else if n=1 then .incY else
  if n%2=0 then .decX (n/2-1) else .decY (n/2-1)

theorem roundtrip (i : Op) : decode (instruction i)=i := by
  cases i with
  | incX => rfl
  | incY => rfl
  | decX j =>
    rw [instruction,decode,if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    congr 1;omega
  | decY j =>
    rw [instruction,decode,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    congr 1;omega

def code : Table → Nat
  | [] => 0
  | i::p => key (instruction i) (code p)

def table : Nat → Nat → Table
  | 0,_ => []
  | f+1,n => if n=0 then [] else
      let (a,b) := split n
      decode a :: table f b

theorem width (p : Table) : p.length≤code p := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons i p ih =>
    rw [List.length_cons,code]
    have := size (instruction i) (code p)
    omega

theorem reads (p : Table) (n : Nat) (l : p.length≤n) : table n (code p)=p := by
  induction p generalizing n with
  | nil => cases n <;> rfl
  | cons i p ih =>
    cases n with
    | zero => simp at l
    | succ n =>
      rw [List.length_cons] at l
      have := size (instruction i) (code p)
      rw [code,table,if_neg (by omega),inverse]
      dsimp only
      rw [roundtrip,ih _ (by omega)]

def pack (a : Job) := key a.2.pc (key a.2.x (key a.2.y (code a.1)))
def visit (n : Nat) : Job :=
  let (pc,u) := split (split n).2
  let (x,v) := split u
  let (y,p) := split v
  (table p p,⟨pc,x,y⟩)

theorem occurs (a : Job) (k : Nat) : visit (key k (pack a))=a := by
  rcases a with ⟨p,t,x,y⟩
  simp only [visit,pack,inverse,reads p _ (width p)]

theorem fair (a : Job) (k : Nat) : ∃n,k≤n ∧ visit n=a :=
  ⟨_,by have := size k (pack a);exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right ..) this),
    occurs a k⟩

end Jobs

end Rule30.DoubleRelay.Bobbin.Track.Post.Reader
