import Rule30.ForwardSlice

/-!
Shorter visits to the rays. The period needed to observe a ray
above a tap follows from the strobe period of the entire band.
It holds through all intervening ticks. A visit can start at any
phase and still give each requested bit directly.
-/
namespace Rule30.ForwardPace
open ForwardSlice
open Rotor.Front.Pair.Compass
open Queue (panel code launch)
open Pulse (Word)
open CTS (Program)
open Ruler (frame)

def date (start duration t : Nat) :=
  start+(t+(duration-start%duration))%duration

def window (f : Source) (start duration : Nat) : Source :=
  fun k t => f k (date start duration t)

def literal (x : Row) (a : Int) : Source := fun k t => run x t (a-k+t)

def valid (p : Program) (s : Stage) (k : Nat) : Prop :=
  match s with
  | .stopped => True
  | .waiting c => k≤depth p (c.head+1)
  | .half c _ _ => k≤depth p (c.head+2)

theorem current (p : Program) (w : Word) :
    genuine p w (literal ((code p).row w) (Queue.stop p)) := by
  intro k t
  rfl

theorem inside (a d t : Nat) (h : 0<d) :
    a≤date a d t ∧ date a d t<a+d := by
  have := Nat.mod_lt (t+(d-a%d)) h
  unfold date
  omega

theorem phase (a d t : Nat) (h : 0<d) : date a d t%d=t%d := by
  have := Nat.mod_lt a h
  rw [date,Nat.add_mod_mod,←Nat.mod_add_mod,show a%d+(t+(d-a%d))=t+d by omega,
    Nat.add_mod_right]

theorem periodic {f : Lane} {d : Nat} (h : ∀ t, f (t+d)=f t) (n : Nat) : f n=f (n%d) := by
  have p (i : Nat) : f (n%d+d*i)=f (n%d) := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.mul_succ,←Nat.add_assoc,h,ih]
  have z := p (n/d)
  rwa [Nat.mod_add_div] at z

variable {p : Program} {w : Word} {f : Source} {h k : Nat}

theorem period (g : genuine p w f) (a : k<depth p h) (t : Nat) :
    f k (t+(panel p).P*2^h)=f k t := by
  let q := panel p
  let x := (code p).row w
  have m := (boundary p h).2
  have z : ∀ j≥Queue.stop p-k, q.after x (2^h) j=x j := by
    intro j hi
    have s := q.periodic (launch 0 w) h 1 j (by unfold q;omega)
    rw [Nat.mul_one] at s
    unfold x
    rw [ForwardQueue.encoded,q.clock]
    exact s
  rw [g,g,Nat.add_comm t,Ruler.add]
  exact Ruler.same z t _ (Int.le_refl _)

theorem observed (g : genuine p w f) (a : k<depth p h) (s t : Nat) :
    window f s ((panel p).P*2^h) k t=f k t := by
  have v : 0<(panel p).P := (panel p).e.positive (panel p).i
  have b := periodic (period g a)
  rw [window,b,phase _ _ _ (Nat.mul_pos v (Nat.two_pow_pos _)),←b t]

theorem measured (g : genuine p w f) (a : k≤depth p h) (s : Nat) :
    window f s ((panel p).P*2^(h+1)) k=f k :=
  funext (observed g (Nat.lt_of_le_of_lt a (farther p (Nat.lt_succ_self _))) s)

end Rule30.ForwardPace
