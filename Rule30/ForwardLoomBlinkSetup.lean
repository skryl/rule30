import Rule30.ForwardLoomBlink

/-! The controls are a single Glass rule, computed one slot at a
time from the untouched literal table. The same rule is used at
every finite length and for every input. -/
namespace Rule30.ForwardLoom.Blink
open Glass
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue (launch)

variable {k : Nat} (p : Plan) (q : Deck k)

def draw : Nat → Deck k
  | 0 => q
  | i+1 =>
    let a := draw i
    a.push (fun _ => pick p a.c i) i

def configure (i : Nat) := pick p (draw p q i).c i

theorem ext (q : Deck k) (i : Nat) (f g : Glass.Rule) (e : f i=g i) :
    q.push f i=q.push g i := by
  have h : prepared f q.c i=prepared g q.c i := by rw [prepared,prepared,first,first,e]
  unfold Deck.push
  congr 2

theorem same (n : Nat) : q.stack (configure p q) n=draw p q n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [Deck.stack,ih,draw]
    exact ext _ i _ _ rfl

def Built (p : Plan) (c : Clock) (i : Nat) :=
  ∀ b, Entry p i b (c.row (launch (3*i) [b])) (slot c i)

theorem Built.mono {p : Plan} {a b : Clock} {i : Nat} (h : Built p b i)
    (g : Covers a b (slot b i-2)) : Built p a i := by
  intro d
  rw [g.point (j:=i) (by omega)]
  apply (h d).transfer
  intro z _ _
  exact g.row _ _ (by omega)

theorem fresh (i : Nat) : Built p (q.stack (configure p q) (i+1)).c i := by
  rw [Deck.stack]
  intro b
  rw [Deck.stays]
  exact produces p _ i (by rw [same];rfl) b

theorem all (n i : Nat) (l : i<n) : Built p (q.stack (configure p q) n).c i :=
  (fresh p q i).mono (q.anchored (configure p q) i n l)

theorem every (i : Nat) : Built p (q.full (configure p q)).c i :=
  (fresh p q i).mono (q.frozen (configure p q) i)

end Rule30.ForwardLoom.Blink
