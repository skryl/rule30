import Rule30.BobbinLogicTailPrimeEpochReleaseHigh

/-!
The signed target operation persists every other tick. At the
intervening dates its two-input parity is even. This algebra is valid
for every common finite continuation of the release history.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Indexed
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open SixPulse Command Release
open Rule30.Pulse.Five (Formula)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

variable {s : Tape} {n k : Nat}

def after : Nat → Trace
  | 0 => []
  | j+1 => cold :: after j

def shape (s : Tape) (n k i : Nat) (b : Bool) (q : Trace) :=
  nonlinear (fun u => mask q s n (branch i k u) b)

theorem Hit.invert (h : Hit s k n) (i : Nat) (b : Bool) (q : Trace) (t : Carry) :
    shape s n k i b (t::q)=(!shape s n k i b q) := by
  let x := fun u => continued q (branch i k u) b s n
  let w := fun u => line q s n (branch i k u) b
  let f := fun u => mask q s n (branch i k u) b
  have g : x true≠x false := ((h.mark i b).advance q).2
  have l : (fun u => mask (t::q) s n (branch i k u) b)=second x w f := by
    funext u d
    obtain ⟨z,v,r⟩ := literals q s n (branch i k u) b d false Switch.zero
    change fill t (continued q (branch i k u) b (attach s n d false Switch.zero)) (n+2)=_
    rw [fill,push,z,v,r,Bool.false_xor]
    rfl
  rw [shape,l]
  exact switch x w f g

theorem Hit.schedule (h : Hit s k n) (i : Nat) (b : Bool) (g : Nat) :
    let e := shape s n k i b []
    let j := e.toNat+2*g
    shape s n k i b (after j)=false ∧ shape s n k i b (after (j+1))=true := by
  have p : shape s n k i b (after ((shape s n k i b []).toNat+2*g))=false := by
    induction g with
    | zero =>
      rw [Nat.mul_zero,Nat.add_zero]
      cases t : shape s n k i b []
      · exact t
      exact (h.invert i b [] cold).trans (by rw [t];rfl)
    | succ g ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,after,after,h.invert,h.invert,ih];rfl
  dsimp only
  rw [after,h.invert,p]
  exact ⟨rfl,rfl⟩

theorem Hit.drive (h : Hit s k n) (i : Nat) (b : Bool) :
    ∃e : Bool,∀g : Nat,
      let j := e.toNat+2*g
      ∃ (a p c l : Bool) (m : Bool → Bool),∀u d y v,
        let z := attach s n d y v
        let r := branch i k u
        let x := continued (after j) r b z
        x n=(u ^^ l) ∧ x (n+1)=(d ^^ m u) ∧
        continued (after (j+1)) r b z (n+2)=(y ^^ signed a p c u d) := by
  refine ⟨shape s n k i b [],?_⟩
  intro g j
  let f := fun u => mask (after (j+1)) s n (branch i k u) b
  have t : nonlinear f=true := (h.schedule i b g).2
  obtain ⟨a,p,c,z⟩ := classify f t
  let x := fun u => continued (after j) (branch i k u) b s n
  let m := fun u => line (after j) s n (branch i k u) b
  have l : x true≠x false := ((h.mark i b).advance (after j)).2
  refine ⟨a,p,c,x false,m,?_⟩
  intro u d y v
  obtain ⟨v₀,v₁,_⟩ := literals (after j) s n (branch i k u) b d y v
  have v₂ := (literals (after (j+1)) s n (branch i k u) b d y v).2.2
  refine ⟨v₀.trans ?_,v₁,v₂.trans ?_⟩
  · change x u=(u ^^ x false)
    cases u
    · rw [Bool.false_xor]
    exact (show ∀a b : Bool, a≠b → a=(true ^^ b) by decide) _ _ l
  rw [←z u d]

end Field.Pair.Prime.Epoch.Half.Memory.Indexed
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
