import Rule30.MovingReelRecast

/-!
Each candidate retains an entire literal true-half word. The block
at digit i reads positions 0, 2^(i+1), 2·2^(i+1), ... independently
of every other digit. No first active digit is computed.
-/
namespace Rule30.MovingReel.Recast
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track (thin thin_length thin_at pick pick_at_of_pos pick_length)
open Ballot (Code seed sample address)

def lane (u : Word) (i : Nat) := pick (2^(i+1)) 0 u
def record (v : Word) : Code := v.map some++[none]
def block (u : Word) (r i : Nat) : Code :=
  if u.length.testBit i then some (sample u r i)::record (lane u i) else [none]

def pack (u : Word) (r : Nat) : Nat → Nat → Code
  | _,0 => []
  | i,n+1 => block u r i++pack u r (i+1) n

def deck (u : Word) (r : Nat) := pack u r 0 (u.length.log2+1)
def row (u : Word) (r : Nat) := seed (deck u r)

variable {u : Word} {r i j n h : Nat}

theorem atLane (u : Word) (i j : Nat) : (lane u i)[j]?=u[address j i]? := by
  rw [lane,pick_at_of_pos (Nat.two_pow_pos _),Nat.add_zero,address,Nat.pow_succ,Nat.mul_assoc]

theorem field (u : Word) (i : Nat) : lane u (i+1)=lane (thin u) i := by
  apply List.ext_getElem?
  intro j
  rw [atLane,atLane,thin_at,address,address,Nat.pow_succ',Nat.mul_assoc]

theorem same (r : Nat) (e : u.length%2=0) (i : Nat) :
    block u r (i+1)=block (thin u) r i := by
  have a : (thin u).length=u.length/2 := by rw [thin_length];omega
  have b : sample u r (i+1)=sample (thin u) r i := by
    rw [sample,sample,←atLane,←atLane,field]
  rw [block,block,b,field,a,Nat.testBit_div_two]

theorem shift (r : Nat) (e : u.length%2=0) (i n : Nat) :
    pack u r (i+1) n=pack (thin u) r i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [pack,pack,same _ e,ih]

theorem cut (r : Nat) (p : 0<u.length) (e : u.length%2=0) :
    deck u r=none::deck (thin u) r := by
  have m : (thin u).length=u.length/2 := by rw [thin_length];omega
  have b : u.length.log2=(thin u).length.log2+1 := by
    rw [m,Nat.log2,if_pos (by omega)]
  rw [deck,deck,b,pack,shift _ e,block,Nat.mod_two_eq_zero_iff_testBit_zero.mp e]
  rfl

theorem skip (r : Nat) (e : u.length%2^(h+1)=2^h) (m : i+n≤h) (k : Nat) :
    pack u r i (n+k)=List.replicate n none++pack u r (i+n) k := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have w : u.length.testBit i=false := by
      rw [Ballot.digits e (by omega),decide_eq_false (by omega)]
    rw [Nat.succ_add,pack,block,w,if_neg (by decide),ih (by omega),
      show i+1+n=i+(n+1) by omega,List.replicate_succ]
    rfl

def rest (u : Word) (r h : Nat) := pack u r (h+1) (u.length.log2-h)

theorem next (r : Nat) (e : u.length%2^(h+1)=2^h) :
    deck u r=List.replicate h none++
      some (sample u r h)::(record (lane u h)++rest u r h) := by
  have q := Ballot.enough e
  rw [deck,show u.length.log2+1=h+(u.length.log2-h+1) by omega,
    skip _ e (by omega),Nat.zero_add,pack,block,Ballot.digits e (Nat.le_refl _),if_pos (by simp)]
  rfl

end Rule30.MovingReel.Recast
