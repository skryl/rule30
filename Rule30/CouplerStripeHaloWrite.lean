import Rule30.CouplerStripeHaloMemory
import Rule30.CouplerStripeHaloReturn

/-! Two consecutive uses of one generated OR. The first operation
changes the physical distance between the end defects. The next
reads the relocated copy of the same value and updates the distance
again. All delays in this statement are independent of the operands. -/
namespace Rule30.WriteChain.Halo
open Strip
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Launch

theorem atCount (m : Nat) (b q : Bool) (v : Word) (k t j : Nat) (a c : Bool)
    (l : k≤3*m+1) (u : 2*j+t≤34)
    (p : let w := stock (3*m+1-k) b (body b (data b q v) k)
         place w t=j ∧ Pair (evolve w t) a c) :
    Mark (run (field m b q v) (4+2*k+t)) (5+k+j) a c := by
  obtain ⟨y,z,_⟩ := arrived m b (guard q v) l
  change evolve (patch m b q v) (4+2*k)=
    stock (3*m+1-k) b (body b (data b q v) k) at y
  change place (patch m b q v) (4+2*k)=5+k at z
  have r := running (patch m b q v) (4+2*k+t)
  rw [add _ (4+2*k) t,place_add,z,y,p.1] at r
  exact markOfPair r p.2 ((near m b q v).after _) (by unfold endpoint;omega)

theorem written (k : Nat) (b q : Bool) (v : Word) :
    let x := field (blocks k) b q v
    let s := b || q
    Mark (run x (clock k)) (slot k) false s ∧
    Mark (run x (clock k+2)) (slot k+(!s).toNat) s false := by
  have l : turns k≤3*blocks k+1 := Nat.le_refl _
  obtain ⟨p,u⟩ := readings k b q v
  have a := p.found (active _ _ _).1
  have d := u.found (active _ _ _).1
  have f : 3*blocks k+1-turns k=0 := Nat.sub_self _
  dsimp only
  rw [slot,show 7+turns k=5+turns k+2 by omega,clock,
      show 4+2*turns k+14+2=4+2*turns k+16 by omega,
      show 5+turns k+2+(!(b || q)).toNat=5+turns k+shift (b || q) by unfold shift;omega]
  exact ⟨atCount (blocks k) b q v (turns k) 14 2 false (b || q) l (by decide) (by rw [f];exact a),
    atCount (blocks k) b q v (turns k) 16 (shift (b || q)) (b || q) false l (by cases b <;> cases q <;> decide) (by rw [f];exact d)⟩

theorem Mark.selector {x : Row} {i : Nat} {c : Bool} (h : Mark x i false c) :
    step x (2*↑i+3)=c ∧ run x 2 (2*↑i+2)=(!step x (2*↑i+3)) := by
  let z : Int := 2*↑i
  have a : step x (z+1)=true := by
    rw [step,Int.add_sub_cancel,h.1 _ (by omega),high,
      show z+1+1=z+2 by omega,h.2.1,h.2.2.1]
    rfl
  have b : step x (z+2)=false := by
    rw [step,show z+2-1=z+1 by omega,show z+2+1=z+3 by omega,h.2.1,h.2.2.1,h.2.2.2.1]
    rfl
  have d : step x (z+3)=c := by
    rw [step,show z+3-1=z+2 by omega,show z+3+1=z+4 by omega,h.2.2.1,h.2.2.2.1,h.2.2.2.2]
    cases c <;> rfl
  refine ⟨d,?_⟩
  change step (step x) (z+2)=(!step x (z+3))
  rw [step,show z+2-1=z+1 by omega,show z+2+1=z+3 by omega,a,b,d]
  cases c <;> rfl

theorem double {u : Row} {i r n : Nat} {s : Bool} (a : Mark u i false s)
    (d : Mark (run u 2) (i+(!s).toNat) s false) (h : Rim u r) (e : r=2*i+2+n) :
    let j := i+(!s).toNat
    Span u n ∧ step u (2*↑i+3)=s ∧ run u 2 (2*↑i+2)=(!step u (2*↑i+3)) ∧
    Mark (run u 2) j s false ∧ Span (run u 2) (n+2*s.toNat) ∧
    step (run u 2) (2*↑j+3)=s ∧
    (Span (run u 4) (n+2*s.toNat+2) ↔ s=true) := by
  obtain ⟨p,f,z⟩ := d.feedback (h.future 2) (n:=n+2*s.toNat)
    (by cases s <;> simp <;> omega)
  rw [f,←run_add _ 2 2] at z
  exact ⟨a.span h e,a.selector.1,a.selector.2,d,p,f,z⟩

theorem twice (k : Nat) (b q : Bool) (v : Word) :
    let m := blocks k
    let s := b || q
    let u := run (field m b q v) (clock k)
    let n := endpoint m v+2
    let i := slot k
    let j := i+(!s).toNat
    Span u n ∧ step u (2*↑i+3)=s ∧ run u 2 (2*↑i+2)=(!step u (2*↑i+3)) ∧
    Mark (run u 2) j s false ∧ Span (run u 2) (n+2*s.toNat) ∧
    step (run u 2) (2*↑j+3)=s ∧
    (Span (run u 4) (n+2*s.toNat+2) ↔ s=true) := by
  obtain ⟨a,d⟩ := written k b q v
  rw [run_add _ (clock k) 2] at d
  have h := (start (blocks k) b q v).1.future (clock k)
  exact double a d h (by unfold slot clock;omega)

end Rule30.WriteChain.Halo
