import Rule30.Cascade

/-!
A finite sequential transducer whose output at each step is independent
of its current input has an ultimately periodic fixed stream. Composition
and an arbitrary fixed delay preserve finiteness. The state bounds here
are explicit, including for a product machine.
-/
namespace Rule30.FiniteDriver

abbrev Stream := Nat → Bool

structure Store where
  Val : Type
  start : Val
  count : Nat
  key : Val → Nat
  below : ∀ a, key a < count
  inject : ∀ a b, key a = key b → a = b

def bit (b : Bool) : Store where
  Val := Bool
  start := b
  count := 2
  key := Bool.toNat
  below := by decide
  inject := by decide

def joint (p q : Store) : Store where
  Val := p.Val × q.Val
  start := (p.start,q.start)
  count := p.count*q.count
  key := fun a => p.key a.1 + p.count*q.key a.2
  below := by
    intro a
    have lt := p.below a.1
    have bd := Nat.mul_le_mul_left p.count (q.below a.2)
    rw [Nat.mul_succ] at bd
    omega
  inject := by
    rintro ⟨a,b⟩ ⟨c,d⟩ eq
    dsimp only at eq
    have mod := congrArg (fun n => n % p.count) eq
    dsimp only at mod
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (p.below a),Nat.mod_eq_of_lt (p.below c)] at mod
    have h := p.inject a c mod
    have k := Nat.eq_of_mul_eq_mul_left (show 0 < p.count by have := p.below a; omega)
      (show p.count*q.key b = p.count*q.key d by omega)
    rw [h,q.inject b d k]

structure Machine where
  state : Store
  out : state.Val → Bool → Bool
  next : state.Val → Bool → state.Val

namespace Machine

def history (m : Machine) (w : Stream) : Nat → m.state.Val
  | 0 => m.state.start
  | i+1 => m.next (history m w i) (w i)

def run (m : Machine) (w : Stream) (i : Nat) := m.out (m.history w i) (w i)
def delayed (m : Machine) := ∀ s b, m.out s b = m.out s false

def identity : Machine where
  state := bit false
  out := fun _ b => b
  next := fun _ b => b

def latch (b : Bool) : Machine where
  state := bit b
  out := fun a _ => a
  next := fun _ x => x

theorem hold (b : Bool) : (latch b).delayed := fun _ _ => rfl

def comp (f g : Machine) : Machine where
  state := joint f.state g.state
  out := fun s b => f.out s.1 (g.out s.2 b)
  next := fun s b => (f.next s.1 (g.out s.2 b), g.next s.2 b)

theorem combine (f g : Machine) (v : Stream) :
    (f.comp g).run v = f.run (g.run v) := by
  have h (i : Nat) :
      (f.comp g).history v i = (show (f.comp g).state.Val from
        (f.history (g.run v) i,g.history v i)) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [history,ih]; rfl
  funext i
  rw [run,h]
  rfl

theorem delayed.comp {f : Machine} (h : f.delayed) (g : Machine) :
    (f.comp g).delayed := by
  intro s b
  exact (h s.1 _).trans (h s.1 _).symm

/-- Prepend n fixed symbols. Store the incoming symbols in the latches. -/
def delay (u : Stream) : Nat → Machine
  | 0 => identity
  | n+1 => (latch (u 0)).comp (delay (fun i => u (i+1)) n)

theorem delay_ok (u : Stream) (n : Nat) (v : Stream) (i : Nat) :
    (delay u n).run v i = if i < n then u i else v (i-n) := by
  induction n generalizing u i with
  | zero => simp [delay,run,identity]
  | succ n ih =>
    rw [delay,combine]
    cases i with
    | zero => rw [if_pos (by omega)]; rfl
    | succ i =>
      change (delay (fun j => u (j+1)) n).run v i = _
      simp only [ih,Nat.succ_lt_succ_iff,Nat.succ_sub_succ]

theorem delay_bound (u : Stream) (n : Nat) : (delay u n).state.count = 2^n * 2 := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    change 2*(delay _ n).state.count = _
    rw [ih,Nat.pow_succ]
    omega

theorem delay_pos (u : Stream) {n : Nat} (p : 0 < n) : (delay u n).delayed := by
  cases n with
  | zero => omega
  | succ n => exact (hold _).comp _

def feedback (m : Machine) : Nat → m.state.Val
  | 0 => m.state.start
  | i+1 =>
    let s := feedback m i
    m.next s (m.out s false)

def source (m : Machine) (i : Nat) := m.out (m.feedback i) false

theorem fixed (m : Machine) (h : m.delayed) : m.run m.source = m.source := by
  have eq (i : Nat) : m.history m.source i = m.feedback i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [history,ih]; rfl
  funext i
  rw [run,eq,h]
  rfl

theorem periodic (m : Machine) :
    ∃ a p : Nat, 0 < p ∧ a+p ≤ m.state.count ∧ ∀ i ≥ a, m.source (i+p) = m.source i := by
  obtain ⟨a,b,lt,le,same⟩ := Cascade.duplicate m.state.count
    (fun i => m.state.key (m.feedback i)) (fun _ => m.state.below _)
  have eq := m.state.inject _ _ same
  have later (k : Nat) : m.feedback (a+k) = m.feedback (b+k) := by
    induction k with
    | zero => exact eq
    | succ k ih =>
      rw [← Nat.add_assoc,← Nat.add_assoc,feedback,feedback,ih]
  refine ⟨a,b-a,by omega,by omega,?_⟩
  intro i hi
  have h := later (i-a)
  rw [show a+(i-a)=i by omega,show b+(i-a)=i+(b-a) by omega] at h
  rw [source,source,h]

end Machine
end Rule30.FiniteDriver
