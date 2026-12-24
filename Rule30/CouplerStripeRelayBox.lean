import Rule30.CouplerStripeRelayStop

/-! Enclose the whole chain between alternating exteriors.
Every station whose source is in the enclosure keeps the same
observed writes. The entire eastern trace repeats. -/
namespace Rule30.WriteChain.Relay
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near Mark)
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Duplex (cap plant)

def period (n : Nat) := 2^(cap n+1)*2
def box (p : Code) (n i m : Nat) :=
  ray (offset (plant p n) (start i)) (period n*m)

private theorem cycle (p : Code) (n m : Nat) :
    let x := plant p n
    Tail (ray x (period n*m)) x 0 := by
  have e := Stripe.tailBeat Strip.alternating (Duplex.started p n).1.2
  have g := Stripe.stretched e (cap n+1)
  rw [show (↑(cap n):Int)+1-↑(cap n+1:Nat)=0 by omega] at g
  dsimp only
  induction m with
  | zero => rw [Nat.mul_zero,Stripe.atZero];exact fun _ _ => rfl
  | succ m ih =>
    rw [Nat.mul_succ,Stripe.rayAdd]
    exact fun i l => (Stripe.rayTail ih _ i l).trans (g i l)

private theorem inside {i n : Nat} (p : Code) (m : Nat) (j : Int)
    (l : 5≤j) (r : j+start i≤cap n) : box p n i m j=row p i j := by
  have e := cycle p n m (j+start i) (by unfold start;omega)
  have a := (Duplex.planted p n _ r)
  rw [box,ray,Stripe.offsetRun,offset,offset]
  rw [ray,offset] at e
  rw [show j+↑(period n*m:Nat)+start i=j+start i+↑(period n*m:Nat) by omega,e,a]
  rfl

variable {i k n : Nat}

theorem coincide (p : Code) (m : Nat) (r : i+1+k≤n) (t : Nat)
    (a : t≤date k+3) (j : Int) (l : 5≤j) (b : j≤12) :
    ray (box p n i m) t j=ray (row p i) t j := by
  have e : Match (box p n i m) (row p i) j (1+2*t) := by
    intro u h g
    exact inside p m u (by omega)
      (by unfold start cap;unfold date at a;omega)
  exact Stripe.cone (m:=1) (t:=t) e _ (Int.le_refl _) (by omega)

structure Also (x : Row) (k : Nat) (r s : Bits) : Prop where
  report : Report x (date k)
  decode : read x (date k)=s
  wait : ∀j≤3*k,Held x (6+2*j) r
  update : Writes x (date k) r s

theorem enclosed {p : Code} (m : Nat) (r : i+1+k≤n) (h : First (tail p i) k) :
    Also (box p n i m) k (p i) (p (i+1+k)) := by
  have z := coincide p m r
  have g := wave h
  have c (t : Nat) (l : t≤date k+3) :
      signal (box p n i m) t=signal (row p i) t := by
    have b := z t l 10 (by decide) (by decide)
    rw [ray,offset,ray,offset,Int.add_comm 10] at b
    exact b
  have d (j : Nat) (l : j≤3*k) : Held (box p n i m) (6+2*j) (p i) := by
    have e := z (6+2*j) (by unfold date;omega)
    rw [Held,e 5 (by decide) (by decide),e 6 (by decide) (by decide)]
    exact g.wait j l
  refine ⟨⟨g.report.1,(c _ (by omega)).trans g.report.2.1,
    fun t a b => (c t (by omega)).trans (g.report.2.2 _ a b)⟩,?_,d,?_⟩
  · rw [Duplex.read,c _ (by omega),c _ (by omega)]
    exact g.decode
  apply compute
  · rw [show date k=6+2*(3*k) by unfold date;omega]
    exact d _ (Nat.le_refl _)
  have e := z (date k) (by omega)
  rw [Packet,e 7 (by decide) (by decide),e 8 (by decide) (by decide),
    e 9 (by decide) (by decide),e 10 (by decide) (by decide),
    e 11 (by decide) (by decide),e 12 (by decide) (by decide)]
  exact (arrives h).2

end Rule30.WriteChain.Relay
