import Rule30.CouplerStripeWeftTape

/-! A triangular inverse sets two operands at every tick of a
westward pass. The prescribed region ends immediately before the
incoming bit at every stage. -/
namespace Rule30.WriteChain.Weft
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Dock (current turn shift slot)
open Splice (pin steps arm pause clock drive writeTime result aligned source span)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

/-- The countdown can use either the accumulator or the latch.
The latter requires the final accumulator to be clear. -/
structure Trailer where
  count : Nat
  side : Bool

def endAt (m : Trailer) (ps : Program) := (↑(pin m.count):Int)-2-↑m.side.toNat+↑ps.length

def chain (m : Trailer) : Program → Row
  | [] => seed (arm m.count false [])
  | p::ps =>
    let j := endAt m ps
    let z : Row := fun i => if i=j then p.2 else p.1
    Stripe.prev (chain m ps) z j

def Fits (x : Row) (m : Trailer) (ps : Program) :=
  ∀i : Int,-1-↑ps.length≤i → i<endAt m ps → x i=chain m ps i

theorem edge (m : Trailer) (p : Bits) (ps : Program) :
    endAt m (p::ps)=endAt m ps+1 := by unfold endAt;simp;omega

variable {x : Row} {m : Trailer} {p : Bits} {ps : Program}

theorem Fits.operands (h : Fits x m (p::ps)) :
    x (endAt m (p::ps)-2)=p.1 ∧ x (endAt m (p::ps)-1)=p.2 := by
  let j := endAt m ps
  let z : Row := fun i => if i=j then p.2 else p.1
  have r : Tail (chain m (p::ps)) z (j-1) := Stripe.rest
  rw [edge,Int.add_sub_cancel]
  change x (j+1-2)=p.1 ∧ x j=p.2
  have a : endAt m (p::ps)=j+1 := edge _ _ _
  have b : 1≤j := by unfold j endAt;rw [Splice.position];cases m.side <;> simp [Bool.toNat] <;> omega
  rw [h _ (by omega) (by omega),h _ (by omega) (by omega),
    r _ (by omega),r _ (by omega)]
  unfold z
  rw [if_neg (by omega),if_pos rfl]
  exact ⟨rfl,rfl⟩

theorem Fits.next (h : Fits x m (p::ps)) : Fits (step x) m ps := by
  let j := endAt m ps
  let z : Row := fun i => if i=j then p.2 else p.1
  have b : Near (step (chain m (p::ps))) (chain m ps) (j-1) := Splice.one _ z j
  intro i l u
  have a := edge m p ps
  have g := h (i-1) (by rw [List.length_cons];omega) (by omega)
  have c := h i (by rw [List.length_cons];omega) (by omega)
  have d := h (i+1) (by rw [List.length_cons];omega) (by omega)
  rw [step,g,c,d]
  exact b _ (by unfold j;omega)

theorem Fits.operate (h : Fits x m (p::ps)) :
    tape (step x) (endAt m ps)=act p (tape x (endAt m (p::ps))) := by
  have a := update h.operands.1 h.operands.2
  rw [edge,Int.add_sub_cancel] at a
  rw [edge]
  exact a

theorem Fits.unique {qs : Program} (a : Fits x m ps) (b : Fits x m qs)
    (l : ps.length=qs.length) : ps=qs := by
  induction ps generalizing x qs with
  | nil => cases qs <;> simp_all
  | cons p ps ih =>
    cases qs with
    | nil => simp at l
    | cons q qs =>
      have v := a.operands
      rw [show endAt m (p::ps)=endAt m (q::qs) by unfold endAt;rw [l]] at v
      have e : p=q := Prod.ext (v.1.symm.trans b.operands.1) (v.2.symm.trans b.operands.2)
      rw [e,ih a.next b.next (by simpa using l)]

end Rule30.WriteChain.Weft
