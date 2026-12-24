import Rule30.CouplerStripeRelayCone

/-! The six-tick transfer regions are installed by the
unmodified two-lane field for every address and every gap. -/
namespace Rule30.WriteChain.Relay
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near Mark)
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {p : Code} {i k : Nat}

theorem enters (h : First (tail p i) k) :
    Enter (row p i) (date k-4) (p i) (p (i+1+k)) := by
  let m := 3*k-2
  let s := p (i+1+k)
  have l := h.positive
  have a := h.loaded (x:=wire (tail p i)) (fun _ _ => rfl)
  have b := a.later (k:=m) (by dsimp [m];omega)
  rw [show 3*k-m=2 by dsimp [m];omega] at b
  have g (j : Int) (u : 7≤j) (r : j≤20) :
      ray (row p i) (6+2*m) j=Duplex.front s (j-13-Duplex.startAt s) := by
    rw [Stripe.rayTail (suffix p i) _ _ u,ray,offset,run_add]
    have z := Duplex.point.bounds (6+m) 2 s
    change Duplex.Fuel _ _ _ s at b
    rw [b.body _ (by omega) (by omega)]
    congr 1
    unfold Duplex.point
    omega
  have z : 4≤Duplex.startAt s := by unfold Duplex.startAt;split <;> omega
  rw [show date k-4=6+2*m by unfold date;dsimp [m];omega]
  refine ⟨stored h m (by dsimp [m];omega),?_,?_,?_,?_,?_⟩
  · intro j u r
    rw [g j u (by omega)]
    simp [Duplex.front];omega
  · change ray _ _ 17=s.1
    rw [g _ (by decide) (by decide)]
    cases e : s.1 <;> simp [Duplex.front,Duplex.startAt,e]
  · rw [g _ (by decide) (by decide)]
    cases e : s.1 <;> simp [Duplex.front,Duplex.startAt,e]
  · change ray _ _ 19=(!s.1)
    rw [g _ (by decide) (by decide)]
    cases e : s.1 <;> simp [Duplex.front,Duplex.startAt,e]
  change ray _ _ 20=(s.1 && s.2)
  rw [g _ (by decide) (by decide)]
  cases e : s.1 <;> simp [Duplex.front,Duplex.startAt,Duplex.value,e]

end Rule30.WriteChain.Relay
