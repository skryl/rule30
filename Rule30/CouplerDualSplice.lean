import Rule30.CouplerDualResult
import Rule30.CouplerStripeRank

/-! To realize one extra output symbol, only two bits on the western
side need to be chosen. Any prescribed physical input prefix extends
through one application of the ternary table. -/
namespace Rule30.Coupler.Wicket.Dual
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x : Row} {a : Int} {t n m k : Nat}

variable {s v : Tape} {y : Row}

def Prints (x : Row) (a : Int) (s : Tape) (n : Nat) :=
  ∀t<n,trace x a t=s t

def Possible (s : Tape) (n : Nat) := ∀a,∃x,Prints x a s n

def Unchanged (x y : Row) (a : Int) (t : Nat) := ∀i,a-↑t<i → y i=x i

theorem choose (x : Row) (a : Int) (t : Nat) (v : Bool) :
    ∃y,Unchanged x y a t ∧ run y t a=v := by
  let q := run x t a ^^ v
  refine ⟨Stripe.changeAt x (a-↑t) q,fun _ l => if_neg (by omega),?_⟩
  have h := Stripe.changed x (a-↑t) q t
  simp only [Stripe.ray,Stripe.offset,Int.sub_add_cancel] at h
  rw [h]
  simp [q,←Bool.xor_assoc]

theorem Unchanged.agree (e : Unchanged x y a n) {i : Int} (l : a-↑n<i-↑t) :
    run y t i=run x t i := light_cone (fun j r _ => e _ (by omega))

theorem Unchanged.traceEq (e : Unchanged x y a n) (l : t<n) :
    trace y a t=trace x a t := by
  rw [trace,trace,e.agree (by omega),e.agree (by omega)]

theorem splice (h : Prints x (a+1) s (n+1)) : ∃z,Prints z a (pass s) (n+2) := by
  obtain ⟨y,e,p⟩ := choose x a n (cell (pass s n))
  obtain ⟨z,f,q⟩ := choose y a (n+1) (cell (pass s (n+1)))
  have u : trace z (a+1) n=s n := by
    rw [←h n (by omega),trace,trace,f.agree (by omega),f.agree (by omega),
      e.agree (by omega),e.agree (by omega)]
  have r : run z n a=cell (pass s n) := (f.agree (by omega)).trans p
  have g : run z n (a+1)=cell (s n) := by
    rw [←u,trace]
    exact (show ∀a b, a=cell (letter a b) by decide) _ _
  refine ⟨z,?_⟩
  intro t l
  by_cases d : t<n
  · rw [f.traceEq (by omega),e.traceEq d,←western,pass,pass,h _ (by omega),h _ (by omega)]
  rcases (show t=n ∨ t=n+1 by omega) with rfl|rfl
  · rw [trace,r,g,pass]
    exact laws.1 _ _
  have b : run z (n+1) (a+1)=cell (s (n+1)) := by
    rw [run,step,Int.add_sub_cancel,r,pass,←u,trace]
    exact (show ∀a b (v : Digit),
      localRule (cell (combine (letter a b) v)) a b=cell v by decide) _ _ _
  rw [trace,q,b,pass]
  exact laws.1 _ _

theorem single (s : Tape) : Possible s 1 := by
  intro a
  let x := fun i : Int => if i=a then cell (s 0) else either (s 0)
  refine ⟨x,?_⟩
  intro t l
  rw [show t=0 by omega,trace,run]
  simp only [x,ite_true,show a+1≠a by omega,ite_false]
  exact (show ∀u : Digit, letter (cell u) (either u)=u by decide) _

theorem grow (h : Possible s n) : Possible (pass s) (n+1) := by
  cases n with
  | zero => exact single _
  | succ n =>
    intro a
    obtain ⟨x,r⟩ := h (a+1)
    exact splice r

end Rule30.Coupler.Wicket.Dual
