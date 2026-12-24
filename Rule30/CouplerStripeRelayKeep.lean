import Rule30.CouplerStripeRelayLoad

/-! The accumulator and guard recur every two ticks for
the entire wait. The first nonempty later slot supplies two data
bits at a time determined by its physical distance. -/
namespace Rule30.WriteChain.Relay
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near Mark)
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Packet (x : Row) (t : Nat) (s : Bits) :=
  ray x t 7=false ∧ ray x t 8=false ∧ ray x t 9=s.1 ∧
  ray x t 10=true ∧ ray x t 11=(!s.1) ∧ ray x t 12=(s.1 && s.2)

private theorem see (p : Code) (i m : Nat) (j : Int) (l : 7≤j) :
    ray (row p i) (6+2*m) j=
      run (run (wire (tail p i)) 6) (2*m) (2*↑(6+m:Nat)+(j-6)) := by
  rw [Stripe.rayTail (suffix p i) _ _ l,ray,offset,←run_add]
  congr 1
  omega

variable {p : Code} {i k : Nat}

theorem waiting (h : First (tail p i) k) (m : Nat) (l : m<3*k) :
    Empty (row p i) (6+2*m) := by
  have a := h.loaded (x:=wire (tail p i)) (fun _ _ => rfl)
  have b := a.later (k:=m) (by omega)
  rw [show 3*k-m=3*k-m-1+1 by omega] at b
  have g := b.wait.1
  rw [Empty,see p i m 7 (by decide),see p i m 8 (by decide),
    see p i m 9 (by decide),see p i m 10 (by decide)]
  exact ⟨g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2⟩

theorem stored (h : First (tail p i) k) (m : Nat) (l : m≤3*k) :
    Held (row p i) (6+2*m) (p i) := by
  induction m with
  | zero => exact loaded h
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ((ih (by omega)).advance (waiting h m l)).2.2

theorem arrives (h : First (tail p i) k) :
    Held (row p i) (date k) (p i) ∧ Packet (row p i) (date k) (p (i+1+k)) := by
  have a := h.loaded (x:=wire (tail p i)) (fun _ _ => rfl)
  have g := a.done
  rw [show date k=6+2*(3*k) by unfold date;omega]
  refine ⟨stored h _ (Nat.le_refl _),?_⟩
  rw [Packet,see p i _ 7 (by decide),see p i _ 8 (by decide),
    see p i _ 9 (by decide),see p i _ 10 (by decide),
    see p i _ 11 (by decide),see p i _ 12 (by decide),
    show 2*(3*k)=6*k by omega]
  exact ⟨g.1.2.1,g.1.2.2.1,g.1.2.2.2.1,g.1.2.2.2.2,g.2.1,g.2.2⟩

end Rule30.WriteChain.Relay
