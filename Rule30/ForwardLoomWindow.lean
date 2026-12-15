import Rule30.ForwardLoomBurst

/-!
Every burst has room to finish before the next physical passage.
The upper bound comes from the Queue header itself, with no change to
the input row or the launch signal.
-/
namespace Rule30.ForwardLoom
open Rotor.Front.Pair.Compass
open CTS (Program Config)
open Pulse (Word)
open Queue (launch)
open ForwardWave (station period flags arrive install Begin)
open ForwardWeave (Post)

def unit (p : Program) := 2^(Queue.data p).length

theorem positive (p : Program) : 0<unit p := Nat.two_pow_pos _

theorem room (p : Program) : unit p<period p := by
  have e : period p=2^(((Queue.data p).length+2-3+4)+1) := by
    unfold period Queue.budget Tally.period HeadBoundary.power
    rw [Nat.mul_one,Nat.pow_succ 2 ((Queue.data p).length+2-3+4),Nat.pow_add]
    ac_rfl
  rw [e]
  have l := Nat.pow_le_pow_right (by decide : 0<2) (by omega :
    (Queue.data p).length≤(Queue.data p).length+2-3+4)
  rw [Nat.pow_succ]
  have := Nat.two_pow_pos (Queue.data p).length
  unfold unit
  omega

theorem digits (w : Word) : w.length≤Queue.body w/2 := by
  induction w with
  | nil => simp
  | cons b w ih => rw [List.length_cons,Queue.body];omega

theorem budget (p : Program) (i : Fin p.size) : (p.rules i).length≤unit p := by
  have u := Queue.enough p i
  have z : Queue.width p≤(Queue.data p).length := by
    rw [Queue.length]
    exact Nat.le_mul_of_pos_right _ p.positive
  exact Nat.le_trans (digits _) (Nat.le_of_lt (Nat.lt_of_lt_of_le
    (Nat.lt_log2_self (n:=Queue.signals (p.rules i)))
    (Nat.pow_le_pow_right (by decide : 0<2)
      (show (Queue.signals (p.rules i)).log2+1≤(Queue.data p).length by omega))))

theorem slotBound (p : Program) (k : Nat) : (k+1)*unit p<period p*2^k := by
  have z : k+1≤2^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ];omega
  rw [Nat.mul_comm (period p)]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ z)
    (Nat.mul_lt_mul_of_pos_left (room p) (Nat.two_pow_pos k))

/-- At any receiving ray use the ordinary carrier tick. The trailing
ticks move east on this ray. Every transmitted component has the same
offset on intervening rays, unless a programmed delay bit intervenes. -/
def tick (p : Program) (s i d : Nat) := ForwardWave.tick (period p*s) i+d

def site (p : Program) (s i d : Nat) : Int := -2-↑i+↑(tick p s i d)

theorem west (p : Program) (s i d : Nat) :
    tick p s (i+2) d=tick p s i d+1 ∧ site p s (i+2) d=site p s i d-1 := by
  unfold site tick ForwardWave.tick
  omega

theorem east (p : Program) (s i d : Nat) :
    tick p s i (d+1)=tick p s i d+1 ∧ site p s i (d+1)=site p s i d+1 := by
  unfold site tick ForwardWave.tick
  omega

variable {p : Program} {w : Word} {s t i j d : Nat}

theorem gap (h : arrive p w j s) (g : arrive p w j t) (a : s<t) :
    s+2^j≤t := by
  have c := ForwardWave.meet h
  by_cases e : t<s+2^j
  · exact False.elim (c.2.2 t a e g)
  omega

/-- Applies also in a gap between two posts, since each pulse reaching
a ray west of a post reached the post itself. -/
theorem separate (h : arrive p w j s) (g : arrive p w j t)
    (a : s<t) (v : d≤(j+1)*unit p) (i : Nat) :
    tick p s i d<tick p t i 0 := by
  have z := Nat.mul_le_mul_left (period p) (gap h g a)
  rw [Nat.mul_add] at z
  have := slotBound p j
  unfold tick ForwardWave.tick
  omega

theorem prompt (c : Post p w) (i : Nat) (h : d≤(c.rank+1)*unit p) :
    tick p (c.time 0) i d<tick p (c.time 1) i 0 :=
  separate (c.reached _) (c.reached _) (c.ordered (by decide)) h _

end Rule30.ForwardLoom
