import Rule30.ForwardWeavePost

/-!
Broad pulse labels for preparing the incoming trit stream. A post need
only compare consecutive arrival labels. If the post is live early
enough and its arrivals close enough together, no transition is missed.
-/
namespace Rule30.ForwardWeave
open Rotor.Front.Pair.Compass
open Queue (launch)
open CTS (Program Config halted)
open Pulse (Word)
open ForwardWave (station flags arrive install Begin Action First)

def interval (h s : Nat) := (s-1)/h

def odd (n : Nat) := decide (n%2=1)

def broad (h s : Nat) := odd (interval h s)

namespace Post
variable {p : Program} {w : Word} {c : Post p w} {h n : Nat}

structure Fits (c : Post p w) (h : Nat) : Prop where
  early : c.time 0≤h
  close : 2^c.rank≤h

theorem Fits.start (g : c.Fits h) : interval h (c.time 0)=0 := by
  have := c.positive
  have := g.early
  exact Nat.div_eq_of_lt (by omega)

theorem Fits.change (g : c.Fits h) (n : Nat) :
    interval h (c.time (n+1))=interval h (c.time n) ∨
    interval h (c.time (n+1))=interval h (c.time n)+1 := by
  have a := c.present n
  have z := g.close
  have v := Nat.two_pow_pos c.rank
  have hi := (c.immediate n).unique (ForwardWave.meet (c.reached n))
  have mono : ∀ {x y : Nat}, x≤y → x/h≤y/h := fun {x y} e =>
    (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_trans (Nat.div_mul_le_self ..) e)
  have t := mono (by omega : c.time n-1≤c.time (n+1)-1)
  have u := mono (by omega : c.time (n+1)-1≤c.time n-1+h)
  rw [Nat.add_div_right _ (by omega : 0<h)] at u
  unfold interval
  omega

end Post

variable {p : Program} {w : Word} {c d : Post p w} {h n : Nat} {x : Nat → Bool}

/-- A finite transition counting changes of a binary message.
The state itself supplies the previous label through its parity. -/
def each (i : Fin 128) (u : Bool) : Fin 128 :=
  if odd i.val=u then i else ⟨(i.val+1)%128,Nat.mod_lt _ (by decide)⟩

def state (x : Nat → Bool) : Nat → Fin 128
  | 0 => 0
  | n+1 => each (state x n) (x (n+1))

def divide (x : Nat → Bool) (n : Nat) := odd ((state x n).val/64)

theorem tick (g : c.Fits h) (e : ∀ n, x n=broad h (c.time n)) (n : Nat) :
    (state x n).val=interval h (c.time n)%128 := by
  induction n with
  | zero => rw [state,g.start];rfl
  | succ n ih =>
    rw [state,each,e,broad]
    split
    · rename_i u
      rw [odd,odd,decide_eq_decide,ih] at u
      have := g.change n
      omega
    rename_i u
    rw [odd,odd,decide_eq_decide,ih] at u
    have := g.change n
    dsimp only
    omega

theorem divided (g : c.Fits h) (e : ∀ n, x n=broad h (c.time n)) (n : Nat) :
    divide x n=broad (h*64) (c.time n) := by
  rw [divide,tick g e,broad,interval,interval,←Nat.div_div_eq_div_mul,
    odd,odd,decide_eq_decide]
  omega

/-- The first known zero launches the slowest bit of a ten-bit counter
whose sole update event is the arrival of a westward pulse. -/
def source (n : Nat) := odd (n%1024/512)

theorem sourced (c : Post p w) (a : c.time 0=1) (u : c.rank=1) (n : Nat) :
    source n=broad (2^10) (c.time n) := by
  rw [source,broad,interval,c.date,a,u,odd,odd,decide_eq_decide]
  omega

end Rule30.ForwardWeave
