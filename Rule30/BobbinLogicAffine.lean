import Rule30.BobbinLogicAffinePower
import Rule30.BobbinLogicDigitsDeadline

/-! On any finite horizon, a count in repeated literal words has an
exact affine output length along the progression of multiples of 5^H.
The input can contain arbitrarily many occurrences of the same count. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Affine
open Action (act below rep history)
set_option Elab.async false

inductive Form where
  | fixed (w : Tape)
  | run (w : Tape)
  | pair (left right : Form)

def Form.eval : Form → Nat → Tape
  | .fixed w,_ => w
  | .run w,n => rep w n
  | .pair u v,n => u.eval n ++ v.eval n

def Form.rate : Form → Nat
  | .fixed _ => 0
  | .run w => w.length
  | .pair u v => u.rate + v.rate

theorem size (g : Form) (n : Nat) :
    (g.eval n).length = g.rate*n + (g.eval 0).length := by
  induction g with
  | fixed w => simp [Form.eval,Form.rate]
  | run w =>
    simp only [Form.eval,Form.rate,show rep w 0=[] by rfl,List.length_nil,Nat.add_zero]
    induction n with
    | zero => rfl
    | succ n ih => rw [rep,List.length_append,ih,Nat.mul_succ,Nat.add_comm]
  | pair a b ha hb =>
    rw [Form.eval,Form.eval,List.length_append,List.length_append,ha,hb,Form.rate,Nat.add_mul]
    omega

private theorem repeated {s w : Tape} (h : act w s=s) (n : Nat) :
    act (rep w n) s=s ∧ (below (rep w n) s).length = (below w s).length * n := by
  induction n with
  | zero =>
    have f : below [] s=[] := (Drift.Sends.empty s).2
    exact ⟨Action.none _, by rw [rep,f];rfl⟩
  | succ n ih =>
    rw [rep,Action.append,Action.below.product,h,List.length_append,ih.1,ih.2,
      Nat.mul_succ,Nat.add_comm]
    exact ⟨rfl,rfl⟩

theorem linear (g : Form) (H : Nat) (s : Tape) (hs : s.length ≤ H+H/2) :
    ∃x,∀n,
      act (g.eval (5^H*n)) s = act (g.eval 0) s ∧
      (below (g.eval (5^H*n)) s).length = x*n + (below (g.eval 0) s).length := by
  induction g generalizing s with
  | fixed w => exact ⟨0,by intro n;simp [Form.eval]⟩
  | run w =>
    have f : below [] s=[] := (Drift.Sends.empty s).2
    refine ⟨(below (rep w (5^H)) s).length,?_⟩
    intro n
    rw [Form.eval,Form.eval,rep.mul,show rep w 0=[] by rfl,f,List.length_nil,
      Nat.add_zero,Action.none]
    exact repeated (hidden _ _ _ hs) _
  | pair a b ha hb =>
    obtain ⟨x,e⟩ := ha s hs
    obtain ⟨y,r⟩ := hb (act (a.eval 0) s) (by rw [Action.length];exact hs)
    refine ⟨x+y,?_⟩
    intro n
    rw [Form.eval,Form.eval,Action.append,Action.append,Action.below.product,
      Action.below.product,(e n).1,(r n).1,List.length_append,List.length_append,
      (e n).2,(r n).2,Nat.add_mul]
    exact ⟨rfl,by omega⟩

def input (p : Digit) (g : Form) (n : Nat) : State := ⟨p,g.eval n⟩

theorem ceiling (s : State) (k : Nat) :
    (turns s k).ones.length ≤ 2^k*s.ones.length := by
  induction k with
  | zero => rw [Nat.pow_zero,Nat.one_mul,turns]; exact Nat.le_refl _
  | succ k ih =>
    rw [turns,turn,Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans (Quinary.next_high ..) (Nat.mul_le_mul_left 2 ih)

/-- Both coefficients stay the same as n varies. No supplied clock
or controller is needed to identify the phase history. -/
theorem affine (p : Digit) (g : Form) {k H e : Nat} (l : k ≤ H) (d : H ≤ e+e/2) :
    ∃x y,y ≤ 2^H*(g.eval 0).length ∧
      ∀n,(turns (input p g (5^e*n)) k).ones.length=x*n+y := by
  let s := history (input p g 0) k
  obtain ⟨x,hx⟩ := linear g e s (by rw [show s=history _ _ by rfl,Block.history_size];omega)
  have f (n : Nat) : turns (input p g (5^e*n)) k =
      ⟨(turns (input p g 0) k).write,below (g.eval (5^e*n)) s⟩ :=
    Block.follows _ _ _ _ (fun t a => ((linear g e t (by omega)).choose_spec n).1)
  have z := ceiling (input p g (5^e*0)) k
  rw [f,Nat.mul_zero] at z
  refine ⟨x,(below (g.eval 0) s).length,Nat.le_trans z ?_,?_⟩
  · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) l)
  intro n
  rw [f]; exact (hx n).2

end Rule30.ForwardLoom.Bobbin.Fifo.Affine
