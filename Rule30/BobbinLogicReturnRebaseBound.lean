import Rule30.BobbinLogicReturnRebaseParity
import Rule30.BobbinLogicReturnRebaseScale

/-! No finite automaton on the literal repeated-block input can
separate the promised valuation parities. Only exponents up to 6s
are needed to refute any particular s-state automaton. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Rebase.Parity
open Calls.Valuation (Automaton)
open Action (rep)
set_option Elab.async false

def Through (f : Nat → Prop) (k : Nat) :=
  ∀t z, size t z≤k → (f (size t z) ↔ even t=true)

/-- Removing a factor five of the period swaps the two answers.
Once the period is prime to five, start at a guaranteed odd case and
add one to four periods to reach a guaranteed even case. -/
theorem limit (p : Nat) (a : 0<p) (m : Nat)
    (f : Nat → Prop) (r : Through f (6*(m+p))) : ¬Calls.Valuation.Period f (m+1) p := by
  induction p using Nat.strongRecOn generalizing m f with
  | ind p ih =>
    intro h
    by_cases e : p%5=0
    · have u : Through (fun x => ¬f (5*x)) (6*(m/5+p/5)) := by
        intro t z l
        dsimp only
        have q : 5*size t z=size (t+1) z := by
          unfold size
          rw [Nat.pow_succ]
          ac_rfl
        rw [q,r _ _ (by omega),even]
        cases even t <;> simp
      apply ih (p/5) (by omega) (by omega) (m/5) _ u
      intro x hx
      dsimp only
      rw [show 5*(x+p/5)=5*x+p by omega]
      exact not_congr (h _ (by omega))
    have u : ∃n, (p*n)%5=1 ∧ 5+p*n≤6*p := by
      have : p%5=1 ∨ p%5=2 ∨ p%5=3 ∨ p%5=4 := by omega
      rcases this with z|z|z|z
      · exact ⟨1,by omega⟩
      · exact ⟨3,by omega⟩
      · exact ⟨2,by omega⟩
      · exact ⟨4,by omega⟩
    obtain ⟨n,g,l⟩ := u
    let y := size 1 (m/5)
    have q : y=25*(m/5)+5 := by
      change 5*(5*(m/5)+1)=_
      omega
    have b : ¬f y := fun h0 => Bool.false_ne_true
      ((r 1 (m/5) (by change y≤_;omega)).mp h0)
    apply b
    apply (h.many y (by omega) n).mpr
    rw [show y+p*n=size 0 ((y+p*n)/5) by change _=1*(5*((y+p*n)/5)+1);omega]
    apply (r _ _ _).mpr rfl
    change 1*(5*((y+p*n)/5)+1)≤_
    omega

theorem enough {s t z d : Nat} (g : size t z≤6*s) (h : 7*s+2≤d) :
    size t z+t+2≤d := by
  have u : 6*t≤5^t+1 := by
    clear g
    induction t with
    | zero => decide
    | succ t ih =>
      rw [Nat.pow_succ]
      cases t with
      | zero => decide
      | succ n =>
        have a : 0<5^n := Nat.pow_pos (by decide)
        rw [Nat.pow_succ] at ih ⊢
        omega
  have a : 5^t≤size t z := Nat.le_mul_of_pos_right _ (by omega : 0<5*z+1)
  omega

namespace Reader
variable {s : Nat} (a : Automaton s) (c : Tape)

def state (n : Nat) := ((c ++ rep unit n).flatMap Gate.slot).foldl a.step a.start
def tape (n : Nat) := Energy.literal 0 (c ++ rep unit n)

theorem append {x y : Nat} (h : state a c x=state a c y) (n : Nat) :
    state a c (x+n)=state a c (y+n) := by
  unfold state at *
  rw [rep.add,rep.add,←List.append_assoc,←List.append_assoc]
  simp only [List.flatMap_append,List.foldl_append] at *
  rw [h]

theorem multiply {x y : Nat} (h : state a c x=state a c y) (n : Nat) :
    state a c (x*n)=state a c (y*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Nat.mul_succ,append a c ih,Nat.add_comm (y*n) x,
      Nat.add_comm (y*n) y,append a c h]

theorem small :
    ∃m p, 0<p ∧ m+p≤s ∧ Calls.Valuation.Period (fun k => a.verdict (tape c (5^k))) (m+1) p := by
  obtain ⟨i,j,b,u,e⟩ := Rule30.Cascade.duplicate s
    (fun k => (state a c (5^k)).val) (fun _ => Fin.isLt _)
  refine ⟨i,j-i,by omega,by omega,?_⟩
  intro k h
  have z : state a c (5^i)=state a c (5^j) := Fin.ext e
  have w := multiply a c z (5^(k-i))
  rw [←Nat.pow_add,←Nat.pow_add,show i+(k-i)=k by omega,
    show j+(k-i)=k+(j-i) by omega] at w
  simpa [Calls.Valuation.Automaton.verdict,tape,Energy.literal,state] using
    iff_of_eq (congrArg a.accept w)

theorem fails : ¬Through (fun k => a.verdict (tape c (5^k))) (6*s) := by
  intro r
  obtain ⟨m,p,k,u,e⟩ := small a c
  exact limit p k m _ (fun t z l => r t z (by omega)) e

end Reader
end Rule30.ForwardLoom.Bobbin.Fifo.Return.Rebase.Parity
