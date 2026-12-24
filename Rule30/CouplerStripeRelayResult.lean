import Rule30.CouplerStripeRelayBox

/-! A recurring pair of physical writes selected by an
unbounded address comparison, within the same field as the
unbounded western spacing changes. -/
namespace Rule30.WriteChain.Relay
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near Mark)
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Duplex (plant)

theorem parallel (p : Code) (n : Nat) :
    Forge.Ongoing (plant p n) ∧
      ∀i k : Nat,i+1+k≤n → First (tail p i) k →
      ∀m : Nat,Also (box p n i m) k (p i) (p (i+1+k)) :=
  ⟨(Duplex.started p n).again,fun _ _ l h m => enclosed m l h⟩

def field (r : Bits) (a b n : Nat) := plant (install r a b) (n+3)

theorem inputs (r : Bits) (a b n : Nat) :
    let x := field r a b n
    x 29=r.1 ∧ x 30=r.2 ∧ ∀j≤n,
    x (53+12*↑j)=decide (j=a) ∧ x (54+12*↑j)=decide (j=b) := by
  have h := Duplex.fixes (install r a b) (show 1≤n+3 by omega)
  refine ⟨h.1,h.2,fun j l => ?_⟩
  have g := Duplex.fixes (install r a b) (show j+3≤n+3 by omega)
  rw [show origin (j+3)+6=53+12*↑j by unfold origin;omega,
    show origin (j+3)+7=54+12*↑j by unfold origin;omega,
    install,if_neg (by omega)] at g
  simpa only [field,Nat.add_right_cancel_iff] using g

def tap (x : Row) (t : Nat) (j : Int) := run x t (29+↑t+j)

theorem physical (p : Code) (n m t : Nat) (j : Int) :
    ray (box p n 1 m) t (5+j)=tap (plant p n) (period n*m+t) j := by
  rw [box,←Stripe.rayAdd,ray,Stripe.offsetRun,offset,offset,tap]
  congr 1
  unfold start
  omega

theorem repeatComparison (r : Bits) (a b n : Nat) (la : a≤n) (lb : b≤n) :
    let x := field r a b n
    Forge.Ongoing x ∧ ∀m : Nat,
      let s := period (n+3)*m
      let t := s+(12+6*min a b)
      (∀u : Nat,6≤u → u<12+6*min a b → tap x (s+u) 5=false) ∧
      tap x t 5=true ∧
      tap x (t+1) 0=r.1 ∧ tap x (t+1) 1=r.2 ∧ tap x (t+1) 2=decide (a≤b) ∧
      tap x (t+2) 3=decide (a=b) ∧
      tap x (t+2) 0=(r.1 ^^ (r.2 || decide (a≤b))) ∧
      tap x (t+3) 1=(r.2 ^^ decide (a<b)) := by
  let p := install r a b
  obtain ⟨_,e,h,_⟩ := launch r a b
  obtain ⟨f,g⟩ := h.arrival
  refine ⟨(parallel p (n+3)).1,fun m => ?_⟩
  have z := enclosed m (show 1+1+index a b≤n+3 by unfold index;omega) f
  rw [e,g] at z
  have t : date (index a b)=12+6*min a b := by unfold date index;omega
  have y (u : Nat) : signal (box p (n+3) 1 m) u=
      tap (field r a b n) (period (n+3)*m+u) 5 := by
    have q := physical p (n+3) m u 5
    rw [ray,offset,show (5:Int)+5=10 by decide,Int.add_comm 10] at q
    exact q
  have s : (decide (a≤b) && decide (b≤a))=decide (a=b) := by
    rw [Bool.eq_iff_iff];simp;omega
  have w : (decide (a≤b) && !decide (b≤a))=decide (a<b) := by
    rw [Bool.eq_iff_iff];simp;omega
  dsimp only
  rw [←t]
  refine ⟨fun u c d => (y u).symm.trans (z.report.2.2 _ c d),
    (y _).symm.trans z.report.2.1,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [Nat.add_assoc,field,←physical]
  · exact z.update.inputs.1
  · exact z.update.inputs.2.1
  · exact z.update.inputs.2.2
  · exact z.update.joint.trans s
  · exact z.update.first
  rw [←w]
  exact z.update.second

end Rule30.WriteChain.Relay
