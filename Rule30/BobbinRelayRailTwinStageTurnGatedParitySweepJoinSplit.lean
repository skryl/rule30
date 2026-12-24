import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepJoinSignal

/-!
The mark is exactly the first unequal ray if the selected digits vanish. Otherwise the natural mismatch comes first.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {y : Tape} {t q F a n i j : Nat}

theorem marked (g : Split (layer x t) y q) (u : F<q) :
    Split (layer (change x F) t) y F := by
  refine ⟨fun z l => (lower x t l).trans (g.same z (by omega)),?_⟩
  rw [differs,g.same F u]
  cases y F <;> decide

theorem preserved (g : Split (layer x t) y q) (u : q<F) :
    Split (layer (change x F) t) y q := by
  refine ⟨fun z l => (lower x t (by omega)).trans (g.same z l),?_⟩
  rw [lower x t u]
  exact g.head

/-- Leave one spare zero bit above the selected low digits on a hit.
Then the natural mismatch and the mark cannot cancel one another. -/
theorem release (f : i<2^n) (g : j<2^n) (h : Rear.cost j≤i) (l : a<n)
    (gap : (i-Rear.cost j)%2^a=0 → (i-Rear.cost j)%2^(a+1)=0) (c : Bool) :
    let t := start (Sweep.total n i j)
    let z := layer (seedAt n i j a c) t
    ∃q,123≤q ∧ q≤tap (a+1) ∧ (q=tap (a+1) ↔ (i-Rear.cost j)%2^a=0) ∧
      Split z (cycle (j != 0).toNat) q := by
  have u : 2*i<2^(n+1) := by rw [Nat.pow_succ];omega
  have v : j<2^(n+1) := by rw [Nat.pow_succ];omega
  have y : Contrast.Live (launch n i j c) (Sweep.total n i j) :=
    entered (legal u) (legal v) c (Nat.le_refl _)
  obtain ⟨m,k,w⟩ := Sweep.rank (r:=Sweep.total n i j) (by unfold Sweep.total pulses bias;omega)
  rw [Sweep.low] at w
  cases m with
  | zero => omega
  | succ m =>
    have p := Contrast.uncoupled w k
    unfold Contrast.Live at y
    rw [←y] at p
    by_cases e : (i-Rear.cost j)%2^a=0
    · have r := (masked h l w).mpr (gap e)
      have d := rising (a+1)
      exact ⟨tap (a+1),deep (by omega),Nat.le_refl _,⟨fun _ => e,fun _ => rfl⟩,
        marked p (Nat.lt_of_lt_of_le d r)⟩
    have r := Nat.lt_of_not_ge (fun t => e ((masked h (Nat.le_of_lt l) w).mp t))
    exact ⟨tap (m+1),deep k,Nat.le_of_lt r,
      ⟨fun z => False.elim (Nat.ne_of_lt r z),fun d => False.elim (e d)⟩,preserved p r⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join
