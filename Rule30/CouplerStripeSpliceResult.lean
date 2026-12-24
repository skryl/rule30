import Rule30.CouplerStripeSpliceChoice
import Rule30.CouplerStripeSpliceDecode

/-! A stored result crosses an arbitrary number of sites to set
the physical duration of the next operation on the same orbit. -/
namespace Rule30.WriteChain.Splice
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem comparison (r : Bits) (a b m w : Nat) :
    let k := Relay.index a b
    let p := Relay.install r a b
    let x := box p 1 k m w
    Receiver x k m r (decide (a≤b),decide (b≤a)) ∧
      Carries x k m w (r.1 ^^ (r.2 || decide (a≤b))) := by
  obtain ⟨_,e,u,_⟩ := Relay.launch r a b
  obtain ⟨h,g⟩ := u.arrival
  have z := receiver m w h
  have v := carries m w h
  rw [e,g] at z v
  exact ⟨z,v⟩

theorem chosen (k m w : Nat) (c : Bool) (l : 0<k) :
    let x := probe k m w c
    Receiver x k m (true,false) (c,true) ∧ Carries x k m w (!c) := by
  have h := select k c l
  have z := receiver m w h
  have v := carries m w h
  have d : command k c (0+1+k)=(c,true) := by rw [command,if_neg (by omega),if_pos (by omega)]
  rw [d] at z v
  have e : result (command k c 0) (c,true)=(!c) := by cases c <;> rfl
  rw [e] at v
  exact ⟨z,v⟩

theorem path (k m w t : Nat) (l : 0<k) (e : t≤clock (steps m)) :
    Stripe.First (run (probe k m w false) (writeTime k+t))
      (run (probe k m w true) (writeTime k+t)) (↑(pin m)-↑t) := by
  rw [run_add,run_add,(chosen k m w false l).2.launch,(chosen k m w true l).2.launch]
  exact carried m (by decide) _ _ t e

theorem outcome (k m w : Nat) (l : 0<k) (c : Bool) :
    let x := probe k m w c
    let u := writeTime k
    let n := steps m
    let t := u+clock n
    Stripe.Gate x stripe (1-4*↑u) ∧ Ended x (source k m+↑(span k w)+1) ∧
    x (remote k m)=c ∧ run x u (pin m)=(!c) ∧ run x t (2*↑n+16)=(!c) ∧
    (∀d,aligned (run x (t+d)) (5+n) ↔ (if c then 4 else 8)≤d) ∧
    (∀s bound,decode w (evolve (arm m (!c) (payload x k m w)) s) bound=
      if s≤bound then some (k,m,s,x) else none) := by
  have h := (chosen k m w c l).2
  have a := finite m w (select k c l)
  have e := (h.tests (steps m) (Nat.le_refl _)).2
  rw [show (↑(pin m):Int)-↑(clock (steps m))=2*↑(steps m)+16 by
    rw [position];unfold clock steps;omega] at e
  refine ⟨a.1,a.2,(pins k m w c).2.2.1,h.seen,e,fun d => ?_,restore h a.2⟩
  have g := h.times (steps m) (Nat.le_refl _) d
  rw [if_pos rfl] at g
  cases c <;> exact g

end Rule30.WriteChain.Splice
