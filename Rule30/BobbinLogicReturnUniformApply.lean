import Rule30.BobbinLogicReturnUniformSet

/-!
A final-phase adjustment can be installed after an arbitrary tape.
The lookup address is the actual cursor sequence starting after the
initial sweep. Both the old and adjusted runs determine this same
sequence autonomously.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform
open Action (act shift history)
open Branch (Same)
set_option Elab.async false

def extend (s : State) (v : Tape) := State.mk s.write (s.ones++v)

def address (s : State) (n : Nat) := history (turn s) n

variable {n : Nat} {v : Tape} {x y : State}

theorem extend.agree (s : State) (h : Same n v []) : agree (extend s v) s n := by
  intro i l
  have e : Same i (s.ones++v) s.ones := by
    intro a size
    rw [Action.append,h.smaller l _ ((Action.length ..).trans size),Action.none]
  have g := congrArg State.write (Block.follows s.write _ _ _ e)
  exact g

theorem extend.next (s : State) (h : Same n v []) :
    (turns (extend s v) (n+1)).write =
      (turns s (n+1)).write + shift v (address s n) := by
  have e := extend.agree s h
  have f : history (extend s v) n = history s n := by
    cases n with
    | zero => rfl
    | succ n =>
      have t : Uniform.agree (extend s v) s n := fun j l => e j (by omega)
      exact t.trace
  rw [feedback,feedback,e n (by omega),f]
  change (turns s n).write + shift (s.ones++v) (history s n) = _
  rw [Action.shift.product,lag]
  exact (show ∀ a b c : Digit,a+(b+c)=a+b+c by decide) _ _ _

theorem agree.of_address (e : x.write=y.write) (g : address x n = address y n) :
    agree x y n := by
  intro i l
  cases i with
  | zero => exact e
  | succ i =>
    have u := congrArg (fun a : Tape => a[i]?) g
    change (history (turn x) n)[i]?=(history (turn y) n)[i]? at u
    rw [history.get _ _ _ (by omega),history.get _ _ _ (by omega)] at u
    rw [Nat.add_comm i 1,turns.add,turns.add]
    exact Option.some.inj u

/-- All executions with the same address require the same old phase
and desired bit. No finiteness hypothesis on the set of inputs. -/
def Consistent (n : Nat) (s : Nat → State) (f : Nat → Bool) :=
  ∀ a b, address (s a) n = address (s b) n →
    (turns (s a) (n+1)).write = (turns (s b) (n+1)).write ∧ f a = f b

theorem program {s : Nat → State} {f : Nat → Bool} (h : Consistent (n+2) s f) :
    ∃ v, (∀ a, agree (extend (s a) v) (s a) (n+2)) ∧
      ∀ a, decode (turns (extend (s a) v) (n+3)).write = f a := by
  classical
  let rep (t : Tape) := if d : ∃ a, address (s a) (n+2) = t then d.choose else 0
  have spec (a : Nat) : address (s (rep (address (s a) (n+2)))) (n+2) =
      address (s a) (n+2) := by
    have d : ∃ b, address (s b) (n+2)=address (s a) (n+2) := ⟨a,rfl⟩
    dsimp only [rep]
    rw [dif_pos d]
    exact d.choose_spec
  let y (t : Tape) := (turns (s (rep t)) (n+3)).write
  let bit (t : Tape) := f (rep t)
  obtain ⟨v,q,d⟩ := install n y bit
  refine ⟨v,fun a => extend.agree (s a) q,?_⟩
  intro a
  let t := address (s a) (n+2)
  have z := d t (Block.history_size ..)
  change decode ((turns (s (rep t)) (n+3)).write + shift v t) = f (rep t) at z
  have u := h (rep t) a (spec a)
  rw [u.1,u.2] at z
  rw [extend.next _ q]
  exact z

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Uniform
