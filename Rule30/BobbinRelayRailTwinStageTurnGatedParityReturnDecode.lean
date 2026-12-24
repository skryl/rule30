import Rule30.BobbinRelayRailTwinStageTurnGatedParityReturnMark

/-!
The first inverse Gate is an exact external decoder of the ancestor and age.
Its depth is unbounded. No step of the forward dynamics invokes this decoder.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

open WriteChain.Strip (backNext)
open WriteChain.Ignition (Free freeOfGate)
open Coupler.Stripe (Gate)
variable {u v : Text} {t m n : Nat}

theorem free (h : Mark u) : Free u := freeOfGate h.1 h.2.2.1

theorem first (h : Mark u) : Gate (WriteChain.Strip.seed u) WriteChain.Strip.stripe 1 := by
  refine ⟨WriteChain.Strip.alternating,by decide,?_,?_⟩
  · intro i g
    exact (WriteChain.Strip.started u).1 i (by omega)
  rw [WriteChain.Strip.firstTen]
  exact h.2.2.1

theorem later (h : Mark u) (t : Nat) : WriteChain.Ignition.stop (WriteChain.Strip.evolve u (t+1))=false := by
  apply Bool.eq_false_iff.mpr
  intro q
  let a : Int := 2*↑(WriteChain.Strip.place u (t+1))+1
  have f := WriteChain.Strip.running u (t+1)
  have g : Gate (Rule30.run (WriteChain.Strip.seed u) (t+1)) WriteChain.Strip.stripe a := by
    refine ⟨WriteChain.Strip.alternating,WriteChain.Strip.low _,fun i l => f.1 i (by unfold a at l;omega),?_⟩
    have w := WriteChain.Ignition.bits f 0 10
    rw [Int.natCast_zero,Int.add_zero] at w
    unfold a
    rw [w]
    unfold Coupler.Stripe.Form
    exact of_decide_eq_true q
  rw [Nat.add_comm t,Rule30.run_add] at g
  have m := Coupler.Stripe.rewind g
  have p := m.prev
  have r := first h
  have b : a-4*↑t-4=1 := by
    rcases Int.lt_trichotomy (a-4*↑t-4) 1 with l|l|l
    · exact False.elim (p.first.2 (r.first.1 _ l))
    · exact l
    exact False.elim (r.first.2 (p.first.1 _ l))
  rw [show a-4*↑t=5 by omega] at m
  exact h.2.2.2 m.2.2.2

theorem decoded (h : Mark u) (t m : Nat) :
    WriteChain.Ignition.scan (WriteChain.Strip.evolve u t) m=if t≤m then some (t,u) else none := by
  have a : WriteChain.Ignition.stop u=true := decide_eq_true h.2.2.1
  induction t generalizing m with
  | zero => cases m <;> simp [WriteChain.Strip.evolve,WriteChain.Ignition.scan,a]
  | succ t ih =>
    cases m with
    | zero => rw [WriteChain.Ignition.scan,later h,if_neg (by decide),if_neg (by omega)]
    | succ m =>
      rw [WriteChain.Ignition.scan,later h,if_neg (by decide),WriteChain.Strip.evolve,backNext (h.1.always _),ih]
      by_cases b : t≤m
      · rw [if_pos b,if_pos (by omega)]
        rfl
      rw [if_neg b,if_neg (by omega)]
      rfl

theorem unique (h : Mark u) (g : Mark v) (eq : WriteChain.Strip.evolve u m=WriteChain.Strip.evolve v n) :
    m=n ∧ u=v := by
  have f := decoded h m (m+n)
  rw [eq,decoded g,if_pos (by omega),if_pos (by omega)] at f
  exact Prod.mk.inj (Option.some.inj f.symm)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
