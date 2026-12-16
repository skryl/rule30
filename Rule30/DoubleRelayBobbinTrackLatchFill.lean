import Rule30.DoubleRelayBobbinTrackLatchStride
import Rule30.DoubleRelayBobbinTrackLatchPair
import Rule30.DoubleRelayBobbinTrackLatchInterval

/-! The halving stages ignore every initial position except multiples
of their joint stride R. Put a freely tunable modular correction in
the first block and cancel the central bit's weight in the third. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Silence
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

def ticket (j : Nat) (u : Word) := power j*Queue.body (Weave.input u)

theorem ticket_add (j : Nat) (u v : Word) :
    ticket j (u++v)=ticket j u+ticket (j+u.length) v := by
  have x : Weave.input (u++v)=Weave.input u++Weave.input v := List.flatMap_append
  rw [ticket,ticket,ticket,x,Queue.append,Weave.length,power_add,Nat.mul_add,Nat.mul_assoc,
    show 3*(8*u.length)=24*u.length by omega]
  rfl

theorem ticket_one (j : Nat) : ticket j [true]=ticket j [false]+14*power j := by
  rw [ticket,ticket,show Queue.body (Weave.input [true])=Queue.body (Weave.input [false])+14
    from rfl,Nat.mul_add,Nat.mul_comm _ 14]

def tile (d : Nat) (b : Bool) := [b]++Z (d-1)
def copies (d : Nat) (b : Bool) : Nat → Word
  | 0 => []
  | k+1 => tile d b ++ copies d b k

def first (R d k : Nat) (b : Bool) :=
  Z d ++ (copies d b k ++ Z (R-d*(k+1)))
def third (R d : Nat) (b : Bool) :=
  tile d b ++ ([!b] ++ Z (R-d-1))
def pair (R d k : Nat) (b : Bool) :=
  first R d k b ++ (Z R ++ (third R d b ++ Z (2*R)))

variable {p R d k : Nat}

theorem tile_length (h : 0<d) (b : Bool) : (tile d b).length=d := by
  rw [tile,List.length_append,Z_length];simp;omega

theorem copies_length (h : 0<d) (b : Bool) (k : Nat) :
    (copies d b k).length=d*k := by
  induction k with
  | zero => rw [copies,List.length_nil,Nat.mul_zero]
  | succ k ih => rw [copies,List.length_append,ih,tile_length h,Nat.mul_succ,Nat.add_comm]

theorem first_length (h : 0<d) (l : d*(k+1)<R) (b : Bool) : (first R d k b).length=R := by
  rw [first,List.length_append,List.length_append,Z_length,Z_length,copies_length h]
  rw [Nat.mul_succ] at *
  omega

theorem third_length (h : 0<d) (l : d<R) (b : Bool) : (third R d b).length=R := by
  rw [third,List.length_append,tile_length h,List.length_append,Z_length]
  simp;omega

theorem room (l : d*(k+1)<R) : d<R := by rw [Nat.mul_succ] at l;omega

theorem pair_length (h : 0<d) (l : d*(k+1)<R) (b : Bool) : (pair R d k b).length=R*5 := by
  rw [pair,List.length_append,List.length_append,List.length_append,
    first_length h l,Z_length,third_length h (room l),Z_length]
  omega

theorem tile_add (j d : Nat) :
    ticket j (tile d true)=ticket j (tile d false)+14*power j := by
  rw [tile,tile,ticket_add,ticket_add,ticket_one]
  simp only [List.length_cons,List.length_nil]
  omega

theorem copies_add (h : Stable p d) (j k : Nat) (l : d≤j) (q : power j%p=power d%p) :
    ticket j (copies d true k)%p=(ticket j (copies d false k)+14*k*power d)%p := by
  induction k generalizing j with
  | zero => simp [copies]
  | succ k ih =>
    rw [copies,copies,ticket_add,ticket_add,tile_length h.pos,tile_length h.pos,tile_add]
    have f := ih (j+d) (by omega) ((h.same j l).trans q)
    have e := plus (plus (rfl : ticket j (tile d false)%p=_) (times (rfl : 14%p=_) q)) f
    rw [e,Nat.mul_succ,Nat.add_mul]
    apply congrArg (·%p);omega

theorem first_add (h : Stable p d) (R k : Nat) :
    ticket 0 (first R d k true)%p=(ticket 0 (first R d k false)+14*k*power d)%p := by
  simp only [first,ticket_add,Z_length,Nat.zero_add,copies_length h.pos]
  have f := copies_add h d k (Nat.le_refl _) rfl
  rw [plus (rfl : ticket 0 (Z d)%p=_) (plus f (rfl : ticket (d+d*k) (Z (R-d*(k+1)))%p=_))]
  apply congrArg (·%p);omega

theorem third_add (h : Stable p d) (j R : Nat) (q : d≤j) :
    ticket j (third R d true)%p=ticket j (third R d false)%p := by
  simp only [third,ticket_add,tile_length h.pos,tile_add]
  simp only [Bool.not_true,Bool.not_false,ticket_one,List.length_cons,List.length_nil]
  have t := times (rfl : 14%p=_) (h.same j q)
  rw [plus (rfl : ticket j (tile d false)%p=_)
      (plus (plus (rfl : ticket (j+d) [false]%p=_) t)
        (rfl : ticket (j+d+(0+1)) (Z (R-d-1))%p=_))]
  apply congrArg (·%p);omega

theorem pair_add (h : Stable p d) (l : d*(k+1)<R) :
    Queue.body (Weave.input (pair R d k true))%p=
      (Queue.body (Weave.input (pair R d k false))+14*k*power d)%p := by
  have t (u : Word) : Queue.body (Weave.input u)=ticket 0 u := by simp [ticket,power]
  rw [t,t,pair,pair,ticket_add 0 (first R d k true),ticket_add 0 (first R d k false),
    first_length h.pos l,first_length h.pos l]
  have q := room l
  have y :
      ticket (0+R) (Z R++(third R d true++Z (2*R)))%p=
      ticket (0+R) (Z R++(third R d false++Z (2*R)))%p := by
    simp only [ticket_add,Z_length,third_length h.pos q]
    exact plus rfl (plus (third_add h _ _ (by omega)) rfl)
  rw [plus (first_add h R k) y]
  apply congrArg (·%p);omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Silence
