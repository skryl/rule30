import Rule30.CompassBellApertureSevenWellRun

/-!
One binary cyclic tag run, including its exact mark set. The
measured Rule 30 sites move 150 cells west each period. The
controls describe diagnostics, all zero for ordinary evolution.
-/
namespace Rule30.Watched.Control.Seven.Edge.Well

theorem sync (g : Twist.Command) (b : Bool) (v : Spring.Controls) :
    let σ := setup g
    ∃ j : Nat → Nat, (∀ n m,n<m → j n<j m) ∧
      (∀ n,j n+2^(560*(n+1))<j (n+1)) ∧
      let y := play σ (signal j v) (initial σ b)
      (∀ n,
        let x := observed g b v n
        (tape σ b).length≤j n ∧ (y (j n)).phase.val=x.toNat ∧
        (y (j n)).tape.head?=some true ∧
        (scanner σ).program.rules (y (j n)).phase=(scanner σ).encode (send x) ∧
        y (j n+1)=choose σ x (v n) (y (j n))) ∧
      (∀ i,(scanner σ).Mark (y i) ↔ ∃ n,j n=i ∧ observed g b v n=true) := by
  obtain ⟨j,h,lag,l,q⟩ := schedule (setup g) b v
  refine ⟨j,h,lag,?_,q⟩
  intro n
  have a := l n
  refine ⟨generated a,(congrArg Fin.val a.1).trans (portNumber _ _),a.2.1,a.2.2,?_⟩
  dsimp only
  rw [play,a.choice]
  have k : signal j v (j n)=v n := by
    have p (r : Nat) : r≤j r := by
      induction r with
      | zero => omega
      | succ r ih => have := h r (r+1) (by omega);omega
    rw [Bool.eq_iff_iff,signal,List.any_eq_true]
    simp only [List.mem_range,Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨r,_,f,g⟩
      have e : r=n := by
        rcases Nat.lt_trichotomy r n with w|w|w
        · have := h _ _ w;omega
        · exact w
        have := h _ _ w;omega
      exact e ▸ g
    intro t
    exact ⟨n,by have := p n;omega,rfl,t⟩
  rw [k]
  rfl

end Rule30.Watched.Control.Seven.Edge.Well
