import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixClassify

/-!
In paired mode the seventh cell computes from adjacent sampled symbols.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Arm} {t p : Nat}

theorem charged (h : Runs x) (g : Nor.Anti x.a 0 (8*p))
    (w : ∀k,Packet x false (t+4*k)) :
    Nor.Charged x.a x.b (fun i => (x.rest i).c) (t+8*p+2) := by
  have z := (slab h).1
  have y := pairs w
  refine Nor.charge ?_ z (by omega) ?_
  · intro i
    rw [show t+8*p+2+2*i=t+2*(4*p+1+i) by omega]
    exact y _
  · have m : Nor.Pair x.a x.b (t+8*p) := by
      rw [show t+8*p=t+2*(4*p) by omega]
      exact y _
    rw [Nor.charging z m (by omega),g _ (by omega)]
    cases e : x.a t with
    | true => rfl
    | false =>
      have a := Nor.charging z (y 0) (by omega)
      simp only [Nat.mul_zero,Nat.add_zero,e] at a
      have u : ∀i, Nor.Pair x.a x.b (t+2+2*i) := by
        intro i
        rw [show t+2+2*i=t+2*(i+1) by omega]
        exact y _
      have d : (x.rest (t+8*p)).c=true := by
        by_cases l : p=0
        · subst p
          have e' := g t (by omega)
          simp [e] at e'
        rw [show t+8*p=t+2+2*(4*p-1) by omega]
        exact (Nor.charge u z (Nat.zero_le _) a (4*p-1)).2
      rw [d];rfl

theorem lowResult (h : Runs x) (g : Nor.Anti x.a 0 (8*p))
    (w : ∀k,Packet x false (t+4*k)) (k : Nat) :
    let q := t+8*p+2
    low x (q+2*k+5)=((!x.a (q+2*k+2)) && x.a (q+2*k)) := by
  let q := t+8*p+2
  have r : Nor.Charged x.a x.b (fun i => (x.rest i).c) q := charged h g w
  obtain ⟨a,b,c⟩ := Nor.shifted (slab h) (Nat.zero_le _) r k
  have y := r (k+2)
  rw [show q+2*(k+2)=q+2*k+4 by omega] at y
  have z := (Nor.shift (slab h) y.1 (by omega) y.2 (a.trans b.symm)).1
  rw [b,c,show q+2*(k+1)=q+2*k+2 by omega] at z
  exact z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
