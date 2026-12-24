import Rule30.CouplerStripeRelayCompare

/-! A nonempty local pair changes the western continuation.
The input guard reappears two sites farther west by the first
write. A low guard exposes another copy of the literal target. -/
namespace Rule30.WriteChain.Relay
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near Mark)
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Face (x : Row) (t : Nat) (s : Bits) :=
  ray x t 4=s.2 ∧ (s.2=false → ray x t 3=s.1 ∧ ray x t 2=false)

private def lead (s : Bits) : Row := fun j =>
  if j=3 then true else front s j

private theorem table : ∀a b : Bool,ray (lead (a,b)) 6 4=b ∧
    (b=false → ray (lead (a,b)) 6 3=a ∧ ray (lead (a,b)) 6 2=false) := by
  decide +kernel

variable {p : Code} {i k : Nat}

private theorem seed (h : First (tail p i) k) : Face (row p i) 6 (p i) := by
  have a := h.ahead
  have e : Match (row p i) (lead (p i)) 2 (3+2*6) := by
    intro j l r
    by_cases g : 7≤j
    · rw [suffix p i _ g,a _ (by unfold origin;omega),lead,if_neg (by omega),
        front,if_neg (by omega),if_neg (by omega)]
    by_cases c : j=5
    · rw [c,(literal p i).1];rfl
    by_cases d : j=6
    · rw [d,(literal p i).2.1];rfl
    have f : base (j+start i)=carrier (j-11) := by
      rw [base,if_neg (by unfold start;omega),if_neg (by unfold start;omega),carrier,carrier]
      exact congrArg (fun r : Int => decide (r=2 ∨ r=4))
        (show (j+start i-11)%6=(j-11)%6 by unfold start;omega)
    have z : row p i j=base (j+start i) := by
      rw [row,offset,wire]
      split
      · rfl
      rw [if_neg (by unfold start;omega),if_neg (by unfold start;omega)]
    rw [z,f]
    rcases show j=2 ∨ j=3 ∨ j=4 by omega with rfl|rfl|rfl <;> rfl
  have g := Stripe.cone (m:=3) (t:=6) e
  have b := table (p i).1 (p i).2
  rw [Face,g 4 (by decide) (by decide),g 3 (by decide) (by decide),
    g 2 (by decide) (by decide)]
  exact b

theorem Face.advance {x : Row} {s : Bits} {t : Nat}
    (e : Face x t s) (h : Held x t s) (a : ray x t 7=false) (b : ray x t 8=false) :
    Face x (t+2) s := by
  have y : ray x (t+1) 5=s.1 ∧ ray x (t+1) 6=s.2 ∧
      ray x (t+1) 4=(s.2 ^^ (s.1 || s.2)) := by
    simp [Stripe.onRay,h.1,h.2,e.1,a,b,localRule]
    cases s.1 <;> cases s.2 <;> rfl
  have u : ray x (t+2) 4=s.2 := by
    rw [show t+2=t+1+1 from rfl,Stripe.onRay]
    simp [y.1,y.2.1,y.2.2,localRule]
  refine ⟨u,fun p => ?_⟩
  obtain ⟨c,d⟩ := e.2 p
  rw [show t+2=t+1+1 from rfl]
  simp [Stripe.onRay,h.1,h.2,e.1,a,b,c,d,p,localRule]

theorem protectedAt (h : First (tail p i) k) :
    Face (row p i) (date k+2) (p i) := by
  have z (m : Nat) (l : m≤3*k) : Face (row p i) (6+2*m) (p i) := by
    induction m with
    | zero => exact seed h
    | succ m ih =>
      have b := waiting h m l
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact (ih (by omega)).advance (stored h _ (by omega)) b.1 b.2.1
  have e : Face (row p i) (date k) (p i) := by
    rw [show date k=6+2*(3*k) by unfold date;omega]
    exact z _ (Nat.le_refl _)
  have q := arrives h
  exact e.advance q.1 q.2.1 q.2.2.1

end Rule30.WriteChain.Relay
