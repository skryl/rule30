import Rule30.CouplerStripeValveStore

/-! One phase programs an arbitrary sequence of commands.
Every configuration of the two literal load sites runs the same
command stream. The count and the compiler operate at setup. -/
namespace Rule30.WriteChain.Valve
open Strip (stripe high low alternating)
open Halo (Start Rim Near Mark Span)
open Abacus
open Bridge
open Forge (focus)
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Coupler.Stripe (ray)

def sequence (v : Mode) (f : Nat → Bool) (k : Nat) :=
  if k<3 then false else f (count v (k-3))
def compiled (n : Nat) (v : Mode) (f : Nat → Bool) :=
  encode n (sequence v f) (width n)

structure Stream (n a : Nat) (v : Mode) (f : Nat → Bool) : Prop where
  finite : a<modulus n
  arrival : ∀j<n,lane (3+j)=v.val → feed n a (3+j)=f (count v j)

theorem compile (n : Nat) (v : Mode) (f : Nat → Bool) :
    Stream n (compiled n v f) v f := by
  refine ⟨bounded _ _ _,?_⟩
  intro j l _
  have h := program n (sequence v f) (Nat.le_refl _) (3+j) (by unfold width;omega)
  rw [sequence,if_neg (by omega),show 3+j-3=j by omega] at h
  exact h

variable {n a : Nat} {v : Mode} {f : Nat → Bool}

theorem Stream.step (h : Stream n a v f) (d q : Bool) (j : Nat)
    (l : j<n) (p : lane (3+j)=v.val) :
    gateAt (device n a v d q) v (date n a (3+j)) q (f (count v j)) := by
  rw [←h.arrival j l p]
  exact gate a d q (by unfold width;omega) p

theorem Stream.hit (h : Stream n a v f) (m : Nat) (l : m<count v n) :
    ∃j<n,lane (3+j)=v.val ∧ count v j=m ∧
      ∀d q,gateAt (device n a v d q) v (date n a (3+j)) q (f m) := by
  obtain ⟨j,p,g,z⟩ := present l
  exact ⟨j,p,g,z,fun d q => by rw [←z];exact h.step d q j p g⟩

theorem Stream.order (h : Stream n a v f) {i j : Nat}
    (p : i<j) (l : j<count v n) :
    ∃s t : Nat,s<t ∧
      ∀d q,gateAt (device n a v d q) v s q (f i) ∧
        gateAt (device n a v d q) v t q (f j) := by
  obtain ⟨g,_,_,r,b⟩ := h.hit i (by omega)
  obtain ⟨k,_,_,e,c⟩ := h.hit j l
  have z := chronological v (i:=g) (j:=k) (by omega)
  exact ⟨date n a (3+g),date n a (3+k),by unfold date;omega,
    fun d q => ⟨b d q,c d q⟩⟩

theorem Stream.inputs (h : Stream n a v f) (m : Nat) (l : m<count v n) (z q : Bool) :
    ∃j<n,∃d : Bool,
      let x := device n a v d q
      let t := date n a (3+j)
      count v j=m ∧ lane (3+j)=v.val ∧ gateAt x v t q (f m) ∧
      ray x t (target v)=z ∧ ray x (t+1) (target v)=(z ^^ (q || f m)) := by
  obtain ⟨j,p,g,e,u⟩ := h.hit m l
  let t := date n a (3+j)
  have w : ∃d,ray (device n a v d q) t (target v)=z := by
    by_cases b : ray (device n a v false q) t (target v)=z
    · exact ⟨false,b⟩
    refine ⟨true,?_⟩
    rw [(dataBit n a v q t).2]
    exact (show ∀x y : Bool,x≠y → (!x)=y by decide) _ _ b
  obtain ⟨d,r⟩ := w
  exact ⟨j,p,d,e,g,u d q,r,by rw [(u d q).2.2,r]⟩

end Rule30.WriteChain.Valve
