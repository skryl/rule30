import Rule30.CopperGuardAtlasTwo

/-!
Give literal i exactly 2^i votes. The resulting displacement
selects one entry of the supplied truth table. High in the
truth table means acceptance, so a high entry is printed as a
low Track selector. No evaluation on the actual input is used
by the layout.
-/
namespace Rule30.Copper.GuardAtlas
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine start input letter cost stream middle slot)
open Track (machine)
open Queue.Flare.Focus.Path (live)
open GuardTrack (table source atCommand size chosen)
set_option maxRecDepth 8192

def votes : Word → Word
  | [] => []
  | a::x => a :: double (votes x)
def decode : Nat → Nat → Word
  | 0,_ => []
  | n+1,i => decide (i%2=1)::decode n (i/2)
def menuBit (f : Word → Bool) (n i : Nat) := !f (decode n i)
def height (n : Nat) := 2*n+10
def raw (f : Word → Bool) (x : Word) :=
  tape (height x.length) (menuBit f x.length) (votes x)
def expanded (f : Word → Bool) (x : Word) :=
  word (height x.length) (menuBit f x.length) (votes x)
def shift (x : Word) := loadAt (height x.length) (votes x).length
def index (x : Word) := shift x+GuardTrack.last (height x.length)
def endAt (f : Word → Bool) (x : Word) :=
  shift x+GuardTrack.finish P (expanded f x) (height x.length)

theorem voteCount (x : Word) : (votes x).length+1=2^x.length := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [votes,List.length_cons,(two _).1,List.length_cons,Nat.pow_succ];omega

theorem decodeVotes (x : Word) : decode x.length ((votes x).count true)=x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [votes,List.count_cons,(two _).2,List.length_cons,decode]
    cases a
    · rw [if_neg (by decide)]
      rw [show (2*(votes x).count true+0)%2=0 by omega,
        show (2*(votes x).count true+0)/2=(votes x).count true by omega,ih]
      rfl
    rw [if_pos (by decide)]
    rw [show (2*(votes x).count true+1)%2=1 by omega,
      show (2*(votes x).count true+1)/2=(votes x).count true by omega,ih]
    rfl

theorem heightBound (n : Nat) : 2^height n=1024*(2^n*2^n) := by
  rw [height,Nat.pow_add,Nat.two_mul,Nat.pow_add,Nat.mul_comm _ (2^10)]

theorem space (x : Word) : room (height x.length) (votes x).length := by
  have q := voteCount x
  have g := Nat.le_mul_of_pos_right (2^x.length) (Nat.two_pow_pos x.length)
  rw [room,heightBound]
  omega

variable (f : Word → Bool) (x : Word)

theorem volume : (expanded f x).length=size (height x.length) :=
  sized _ _ _ (space x)

theorem selected : chosen (expanded f x) (height x.length)=(!f x) := by
  rw [expanded,word,lookup _ _ _ (space x),menuBit,decodeVotes]

theorem shifted (i : Nat) :
    atCommand P (raw f x) (shift x+i)=atCommand P (expanded f x) i :=
  later _ _ _ (space x) _

theorem uniformWidth : (raw f x).length=4*samples (height x.length) (2^x.length-1)+1 := by
  have g : (votes x).length=2^x.length-1 := by have := voteCount x;omega
  rw [raw,tape,(dimensions _).1,(balanced _ _ _ (space x)).1,g]

end Rule30.Copper.GuardAtlas
