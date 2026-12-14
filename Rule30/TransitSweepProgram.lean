import Rule30.TransitSweepScan

/-!
An effective backward compiler chooses one starting launch. There
is no choice of gates or timing during the simulation. Restore the
desired pair D,B in front of any sufficiently late next slot and
invert the handoff. Its leading bit forces the old target C. This
preserves an arbitrary terminal word beyond the final answer.
-/
namespace Rule30.Transit.Sweep
open Arithmetic (Tape Agree)
open Link (push)
open Post (decode)

abbrev Input := Bool × Bool

def reduce (d : Device) : Nat → Bool → List Input → Bool
  | _, a, [] => a
  | n, a, v::w => reduce d (n+1) ((gate d n).apply a v.1 v.2) w

def prior (d : Device) (n : Nat) (a b : Bool) (k : Nat) :=
  let r := slot d n a b
  r+4*(k-correction d n r)

def compile (d : Device) : Nat → Bool → List Input → Nat → Nat
  | _, _, [], k => k
  | n, a, v::w, k => prior d n a v.1
      (compile d (n+1) ((gate d n).apply a v.1 v.2) w k)

def terminal (d : Device) (n : Nat) (a : Bool) (w : List Input)
    (m : Nat) (v : Tape) (lo : Nat) :=
  decode (bank d (n+w.length)) (push (reduce d n a w) v) (m+1)+2^(m+1)*(lo+2)

def choose (d : Device) (n : Nat) (a : Bool) (w : List Input)
    (m : Nat) (v : Tape) (lo : Nat) :=
  compile d n a w (terminal d n a w m v lo)

variable (d : Device) {n k : Nat} {a : Bool} {w : List Input}

theorem prior.correct (n : Nat) (a b : Bool) (lo : 2≤k) :
    let q := prior d n a b k
    k≤q ∧ route d n q=k ∧ bank d n q 0=a ∧ bank d n q 1=b := by
  have h := correction.small d n (slot d n a b)
  refine ⟨by dsimp only [prior];omega,?_,slot.read d n a b _⟩
  rw [prior,route.block _ _ _ _ (slot.small ..)]
  omega

theorem compiled (lo : 2≤k) (last : bank d (n+w.length) k 0=reduce d n a w) :
    let q := compile d n a w k
    k≤q ∧ bank d n q 0=a ∧ visit d n q w.length=k ∧
      ∀ j, (l : j<w.length) → operand d n q j=w[j] := by
  induction w generalizing a n with
  | nil => exact ⟨Nat.le_refl _,last,rfl,fun j l => by simp at l⟩
  | cons v w ih =>
    let f := (gate d n).apply a v.1 v.2
    let u := compile d (n+1) f w k
    let q := prior d n a v.1 u
    have endbit : bank d (n+1+w.length) k 0=reduce d (n+1) f w := by
      rw [show n+1+w.length=n+(v::w).length by simp;omega]
      exact last
    obtain ⟨p,y,z,h⟩ := ih endbit
    obtain ⟨t,s,x,b⟩ := prior.correct d n a v.1 (Nat.le_trans lo p)
    have next : visit d n q 1=u := s
    rw [compile]
    refine ⟨Nat.le_trans p t,x,?_,?_⟩
    · rw [List.length_cons,Nat.add_comm w.length 1,visit.add,next]
      exact z
    intro j lt
    cases j with
    | zero =>
      have new : bank d (n+1) (route d n q) 0=f := by rw [s];exact y
      rw [pass,toffoli,x,b] at new
      have c : bank d n q 2=v.2 := Bool.xor_left_inj.mp new
      exact Prod.ext b c
    | succ j =>
      rw [List.getElem_cons_succ,operand,Nat.add_comm j 1,state.suffix,next]
      exact h j (by simp at lt;omega)

theorem program (n : Nat) (a : Bool) (w : List Input) (m : Nat) (v : Tape) (lo : Nat) :
    let q := choose d n a w m v lo
    lo≤q ∧ state d n q 0 0=a ∧
      (∀ j, (l : j<w.length) → operand d n q j=w[j]) ∧
      Agree (m+1) (state d n q w.length) (push (reduce d n a w) v) := by
  let t := push (reduce d n a w) v
  let k := terminal d n a w m v lo
  have hi : lo+2≤k := Wake.late _ _ _
  have eq : Agree (m+1) (bank d (n+w.length) k) t := by
    have u := bank.digital d (n+w.length)
    intro j l
    exact (u.stable l _ _).trans (decode.reads u _ _ _ l)
  have endbit : bank d (n+w.length) k 0=reduce d n a w := eq 0 (by omega)
  obtain ⟨p,x,last,h⟩ := compiled d (by omega) endbit
  refine ⟨Nat.le_trans (Nat.le_trans (Nat.le_add_right ..) hi) p,x,h,?_⟩
  rw [state,choose,last]
  exact eq

end Rule30.Transit.Sweep
