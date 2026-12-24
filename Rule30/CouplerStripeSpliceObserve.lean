import Rule30.CouplerStripeSpliceResult

/-! The current normalized physical word suffices for exact
external readback of the entire initial row. Both comparison inputs
have explicit literal coordinates in the same installation. -/
namespace Rule30.WriteChain.Splice
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x : Row} {k m w i t : Nat} {v : Word} {b : Bool}

theorem view (h : Carries x k m w b) (s : Nat) :
    let u := arm m b (payload x k m w)
    Ignition.Frame (run x (writeTime k+s)) (place u s) (evolve u s) := by
  dsimp only
  rw [run_add,h.launch]
  have a := stamped m b (payload x k m w)
  exact ⟨running _ _,a.1.always _,a.2.1.always _⟩

theorem observed (h : Carries x k m w b) (e : Ended x (source k m+↑(span k w)+1))
    (r : Ignition.Frame (run x (writeTime k+t)) i v) (bound : Nat) :
    decode w v bound=if t≤bound then some (k,m,t,x) else none := by
  rw [(r.unique (view h t)).2]
  exact restore h e t bound

theorem physical (r : Bits) (a b m w : Nat) :
    let k := Relay.index a b
    let p := Relay.install r a b
    let x := box p 1 k m w
    x (source k m)=r.1 ∧ x (source k m+1)=r.2 ∧
    (∀j<k+w,
      let z := source k m+12*↑(j+2:Nat)
      x z=decide (j=a) ∧ x (z+1)=decide (j=b)) ∧
    (∀d,aligned (run x (writeTime k+clock (steps m)+d)) (5+steps m) ↔
      pause (r.1 ^^ (r.2 || decide (a≤b)))≤d) := by
  let p := Relay.install r a b
  let k := Relay.index a b
  have g := address p 1 k m w 0 (by omega)
  dsimp only at g
  rw [show source k m+12*↑(0:Nat)=source k m by omega] at g
  refine ⟨g.1,g.2,?_,fun d => ?_⟩
  · intro j l
    have h := address p 1 k m w (j+2) (show j+2≤k+w+1 by unfold k;omega)
    have q : p (1+(j+2))=(decide (j=a),decide (j=b)) := by
      unfold p
      rw [Relay.install,if_neg (by omega)]
      simp;omega
    dsimp only at h
    rw [q] at h
    exact h
  have u := (comparison r a b m w).2.times _ (Nat.le_refl _) d
  rw [if_pos rfl] at u
  exact u

end Rule30.WriteChain.Splice
