import Rule30.BobbinRelayRailTwentyThreeStrikeSparse

/-! The same three-bit instruction coexists with all assignments to a finite set of arbitrarily many distant pins through three consecutive ticks. Neither the instructions nor the times are supplied to the orbit. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {i j n t : Nat} {a x y z : Data} {p : Bool} {q : Bool → Bool} {r : Bool → Bool → Bool}

theorem triple.again {b c d : Bool} (h : triple a i t b c d) (e : i≤j) (m : Nat) :
    triple a i (t+clockSize j*m) b c d := by
  rw [triple,show t+clockSize j*m+1=t+1+clockSize j*m by omega,
    show t+clockSize j*m+2=t+2+clockSize j*m by omega]
  unfold clockSize
  simp only [Three.rotate _ _ _ e]
  exact h

theorem scheduled (w : t<7993) (h : Three.applies t p q r) (x y z : Data) (n : Nat) :
    Three.applies (schedule t x y z n) p q r ∧
      ∀a : Data,∀i<n,triple a (depth (i+1)) (schedule t x y z n) (x i) (y i) (z i) := by
  induction n with
  | zero => exact ⟨h,fun _ _ l => False.elim (Nat.not_lt_zero _ l)⟩
  | succ n ih =>
    rw [schedule]
    have e : 2≤depth n := depthBound (Nat.zero_le n)
    refine ⟨ih.1.later e _,?_⟩
    intro a i u
    by_cases l : i=n
    · subst i
      exact newTriple (duration w x y z n) _ _ _ a
    exact (ih.2 a i (by omega)).again (depthBound (by omega : i+1≤n)) _

theorem together (p : Bool) (q : Bool → Bool) (r : Bool → Bool → Bool)
    (x y z : Data) (n : Nat) :
    ∃s,∀m,let t := s+clockSize (depth n)*m
      Three.applies t p q r ∧
      ∀a : Data,∀i<n,triple a (depth (i+1)) t (x i) (y i) (z i) := by
  obtain ⟨t,w,h⟩ := Three.complete p q r
  obtain ⟨g,u⟩ := scheduled w h x y z n
  refine ⟨schedule t x y z n,fun m => ?_⟩
  have e : 2≤depth n := depthBound (Nat.zero_le n)
  exact ⟨g.later e m,fun a i l => (u a i l).again (depthBound l) m⟩

theorem enumerate (p : Bool) (q : Bool → Bool) (r : Bool → Bool → Bool)
    (a x y z : Data) (n : Nat) :
    ∃s,∀m,let t := s+clockSize (depth n)*m
      Three.applies t p q r ∧ ∀i<n,
        let d := depth (i+1)
        pins 0 t a d=x i ∧ pins 0 (t+1) a d=y i ∧ pins 0 (t+2) a d=z i := by
  let twist := fun (u : Data) i => a (depth (i+1)) ^^ u i
  obtain ⟨s,h⟩ := together p q r (twist x) (twist y) (twist z) n
  refine ⟨s,fun m => ⟨(h m).1,?_⟩⟩
  intro i l
  have w := (h m).2 a i l
  have f (a b : Bool) : (a ^^ (a ^^ b))=b := by cases a <;> cases b <;> rfl
  simpa only [triple,twist,f] using w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
