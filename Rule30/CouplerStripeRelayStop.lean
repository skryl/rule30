import Rule30.CouplerStripeRelayGuard

/-! An occupied station can change both of its own bits,
but the first updated bit cannot propagate on the same leading
light ray past that station. Later arrivals remain possible. -/
namespace Rule30.WriteChain.Relay
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near Mark)
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

private theorem past {x y : Row} {d : Int} (e : Near x y d) (t : Nat) :
    Near (ray x t) (ray y t) (d-2*↑t) := by
  intro j l
  exact e.after t _ (by omega : j+↑t≤d-↑t)

private theorem more {x y : Row} (e : Near x y 4) (a : x 5=y 5) (b : x 6=y 6) :
    Near x y 6 := by
  intro j l
  by_cases g : j≤4
  · exact e _ g
  rcases show j=5 ∨ j=6 by omega with rfl|rfl <;> assumption

private theorem twice {x y : Row} {s : Bits} {t : Nat}
    (e : Near (ray x t) (ray y t) 4) (a : Held x t s) (b : Held y t s)
    (p : ray x (t+1) 5=s.1 ∧ ray x (t+1) 6=s.2)
    (q : ray y (t+1) 5=s.1 ∧ ray y (t+1) 6=s.2) :
    Near (ray x (t+2)) (ray y (t+2)) 4 := by
  have r := past (more e (a.1.trans b.1.symm) (a.2.trans b.2.symm)) 1
  rw [←Stripe.rayAdd,←Stripe.rayAdd] at r
  have z := past (more r (p.1.trans q.1.symm) (p.2.trans q.2.symm)) 1
  rw [←Stripe.rayAdd,←Stripe.rayAdd] at z
  exact z

variable {p q : Code} {i k : Nat}

theorem protectedWest (h : First (tail p i) k) (g : First (tail q i) k)
    (e : Near (row p i) (row q i) 6) :
    Near (ray (row p i) (date k+2)) (ray (row q i) (date k+2)) 4 := by
  have r : p i=q i := by
    apply Prod.ext
    · rw [←(literal p i).1,←(literal q i).1,e 5 (by decide)]
    rw [←(literal p i).2.1,←(literal q i).2.1,e 6 (by decide)]
  have a : Near (row p i) (row q i) 16 := by
    intro j l
    by_cases u : j≤6
    · exact e _ u
    rw [suffix _ _ _ (by omega),suffix _ _ _ (by omega),h.ahead _ (by unfold origin;omega),
      g.ahead _ (by unfold origin;omega)]
  have b (m : Nat) (l : m≤3*k) :
      Near (ray (row p i) (6+2*m)) (ray (row q i) (6+2*m)) 4 := by
    induction m with
    | zero => exact past a 6
    | succ m ih =>
      have x := stored h m (by omega)
      have y := stored g m (by omega)
      have j := x.advance (waiting h m l)
      have v := y.advance (waiting g m l)
      rw [←r] at y v
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact twice (ih (by omega)) x y ⟨j.1,j.2.1⟩ ⟨v.1,v.2.1⟩
  have u := b (3*k) (Nat.le_refl _)
  rw [show 6+2*(3*k)=date k by unfold date;omega] at u
  have x := (write h).inputs
  have y := (write g).inputs
  have z := (arrives g).1
  rw [←r] at y z
  exact twice u (arrives h).1 z ⟨x.1,x.2.1⟩ ⟨y.1,y.2.1⟩

private theorem block {x y : Row} (e : Near x y 4)
    (h : x 4=true ∨ ray x 1 2=true) : Near (ray x 2) (ray y 2) 1 := by
  have z : Near (ray x 1) (ray y 1) 2 := past e 1
  rcases h with v|v
  · have a : Near (ray x 1) (ray y 1) 3 := by
      intro j l
      by_cases u : j≤2
      · exact z _ u
      rw [show j=3 by omega,show (1:Nat)=0+1 from rfl,Stripe.onRay,Stripe.onRay,
        Stripe.atZero,Stripe.atZero]
      simp [localRule,←e 4 (by decide),v,e 3 (by decide)]
    have b := past a 1
    rw [←Stripe.rayAdd,←Stripe.rayAdd] at b
    exact b
  intro j l
  by_cases u : j≤0
  · exact past e 2 _ u
  rw [show j=1 by omega,show (2:Nat)=1+1 from rfl,Stripe.onRay x 1,Stripe.onRay y 1]
  simp [localRule,←z 2 (by decide),v,z 1 (by decide)]

theorem blocked (h : First (tail p i) k) (g : First (tail q i) k)
    (e : Near (row p i) (row q i) 6) (a : Active (p i)) (t : Nat) :
    Near (ray (row p i) (date k+4+t)) (ray (row q i) (date k+4+t)) (1-2*↑t) := by
  have f := protectedAt h
  have u : ray (row p i) (date k+2) 4=true ∨
      ray (ray (row p i) (date k+2)) 1 2=true := by
    cases b : (p i).2 with
    | true => exact Or.inl (f.1.trans b)
    | false =>
      have c : (p i).1=true := by
        cases d : (p i).1 with
        | true => rfl
        | false => exact False.elim (a (Prod.ext d b))
      right
      rw [←Stripe.rayAdd,Stripe.onRay]
      simp [localRule,(f.2 b).1,(f.2 b).2,c]
  have r := block (protectedWest h g e) u
  rw [←Stripe.rayAdd,←Stripe.rayAdd] at r
  have z := past r t
  rw [←Stripe.rayAdd,←Stripe.rayAdd] at z
  exact z

theorem closed (h : First (tail p (i+1)) k) (g : First (tail q (i+1)) k)
    (e : Near (row p (i+1)) (row q (i+1)) 6) (a : Active (p (i+1))) :
    resultA p i (k+1)=resultA q i (k+1) := by
  have z := blocked h g e a 4 (-7) (by decide)
  rw [preceding,preceding,show (-7:Int)+12=5 by decide,
    show date k+4+4=date (k+1)+2 by unfold date;omega] at z
  exact z

end Rule30.WriteChain.Relay
