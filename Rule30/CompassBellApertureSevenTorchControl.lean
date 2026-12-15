import Rule30.CompassBellApertureSevenTorchSource

namespace Rule30.Watched.Control.Seven.Edge.Torch

theorem joint (cs : List Bool) (k : Nat) (p q : Bool) (u : k≤cs.length+1) :
    let s := (install cs.length k p q).row cs
    let c := source cs k p q
    let y := output k (Rotor.count cs) p q
    Result s y (due cs.length k (Rotor.count cs)) ∧
    Records (rest cs.length) (false::cs) s ∧
    Anchor.Dialog c c.tape.length cs ∧
    (Anchor.reports c ↔ y=true) ∧ (y=false → Anchor.alive c) := by
  rw [wired]
  have h := supported cs k p q
  have a := answer cs k p q u
  have v := installed cs k p q u
  have b : remaining (rest cs.length) cs≤blocks cs.length+3 := by
    unfold remaining rest blocks;omega
  refine ⟨a,v,Anchor.follow h v (quiet cs k p q u) b,
    (Anchor.exact h).symm.trans (Anchor.answer a),?_⟩
  intro e
  rw [e] at a
  exact Anchor.running h a

theorem compare (k n : Nat) :
    output k n false true=decide (n≠k) ∧ output k n true false=decide (k≤n) ∧
    output k n false false=decide (k<n) := by
  unfold output
  split
  · simp [show n≠k by omega,show k≤n by omega];omega
  split
  · simp_all
  simp [show n≠k by omega,show ¬k≤n by omega];omega

theorem different (cs : List Bool) (k : Nat) (u : k≤cs.length+1) :
    let s := (install cs.length k false true).row cs
    let c := source cs k false true
    (alarm.eventually s ↔ Rotor.count cs≠k) ∧
    (Anchor.reports c ↔ Rotor.count cs≠k) ∧
    (Rotor.count cs=k → Anchor.alive c) := by
  obtain ⟨v,_,_,p,q⟩ := joint cs k false true u
  rw [(compare k _).1] at v p q
  refine ⟨(Anchor.answer v).trans decide_eq_true_iff,p.trans decide_eq_true_iff,?_⟩
  intro e;apply q;simp [e]

end Rule30.Watched.Control.Seven.Edge.Torch
