import Rule30.BobbinLogicTailPrimeEpochSwitchScanBlank

/-! Every finite prefix returns exactly, while the whole word on the
single-bit seed never returns. The argument for finite prefixes is
purely algebraic and applies to every initial word. -/

namespace Rule30.WriteChain.Scan

set_option maxHeartbeats 5000000

private def bit (high : Bool) (v : Cell) := if high then v.2 else v.1

private def Earlier (n : Nat) (high : Bool) (w v : Word) :=
  Agree n w v ∧ (high=true → (w n).1=(v n).1)

variable {w v : Word} {n : Nat} {b : Bool}

private theorem stable (h : Earlier n b w v) (u : Port) :
    Earlier n b (sweep u w) (sweep u v) ∧
    (bit b (sweep u w n)=bit b (sweep u v n) ↔ bit b (w n)=bit b (v n)) := by
  refine ⟨⟨h.1.sweep_eq _,?_⟩,?_⟩
  · intro hb
    rw [sweep,sweep,h.1.flow_eq _ _ (Nat.le_refl _)]
    change ((w n).1 ^^ _) = ((v n).1 ^^ _)
    rw [h.2 hb]
  rw [sweep,sweep,h.1.flow_eq _ _ (Nat.le_refl _)]
  have check : ∀ (a k x y m t b : Bool), (b=true → x=m) →
      (bit b (write (a,k) (x,y))=bit b (write (a,k) (m,t)) ↔
       bit b (x,y)=bit b (m,t)) := by decide +kernel
  exact check _ _ _ _ _ _ _ h.2

private theorem repeatBits (h : Earlier n b w v) (c : Bool) (j : Nat) :
    let u := evolve (inlet c) w j
    let z := evolve (inlet c) v j
    Earlier n b u z ∧ (bit b (u n)=bit b (z n) ↔ bit b (w n)=bit b (v n)) := by
  induction j with
  | zero => exact ⟨h,Iff.rfl⟩
  | succ j ih =>
    obtain ⟨a,e⟩ := stable ih.1 (inlet c j)
    exact ⟨a,e.trans ih.2⟩

private theorem double {p : Nat} {c : Bool}
    (h : Earlier n b (evolve (inlet c) w p) w) :
    Earlier n b (evolve (inlet c) w (p+p)) w ∧
      bit b (evolve (inlet c) w (p+p) n)=bit b (w n) := by
  rw [plus]
  obtain ⟨a,e⟩ := repeatBits h c p
  refine ⟨⟨fun i hi => (a.1 i hi).trans (h.1 i hi),
    fun hb => (a.2 hb).trans (h.2 hb)⟩,?_⟩
  exact (show ∀x y z : Bool, (x=y ↔ y=z) → x=z by decide) _ _ _ e

theorem period (c : Bool) (w : Word) (n : Nat) :
    Agree n (evolve (inlet c) w (4^n)) w := by
  induction n with
  | zero => exact fun _ l => False.elim (by omega)
  | succ n ih =>
    have a : Earlier n false (evolve (inlet c) w (4^n)) w :=
      ⟨ih,fun h => False.elim (by contradiction)⟩
    have f := double a
    have b : Earlier n true (evolve (inlet c) w (4^n+4^n)) w :=
      ⟨f.1.1,fun _ => f.2⟩
    have g := double b
    rw [Nat.pow_succ,show 4^n*4=4^n+4^n+(4^n+4^n) by omega]
    intro i hi
    by_cases e : i=n
    · subst i
      exact Prod.ext (g.1.2 rfl) g.2
    exact g.1.1 i (by omega)

theorem cycle (c : Bool) (w : Word) (n t : Nat) :
    Agree n (evolve (inlet c) w (t+4^n)) (evolve (inlet c) w t) := by
  rw [Nat.add_comm,plus,no_return]
  exact period _ _ _

/-- A fixed initial patch generates arbitrarily deep distinctions.
The first n cells agree, but some cell below 4^n differs, for every
starting time. Both claims hold on simultaneous physical rows. -/
theorem deep (n t : Nat) :
    let u := rowWord pulses true 1 (t+4^n)
    let v := rowWord pulses true 1 t
    Agree n u v ∧ ¬Agree (4^n) u v := by
  dsimp only
  rw [(actual _).2,(actual _).2,same_width,same_width]
  refine ⟨cycle _ _ _ _,?_⟩
  have pos : 0<4^n := Nat.pow_pos (by decide)
  have h := separate t (4^n-1)
  rwa [show 4^n-1+1=4^n by omega] at h

end Rule30.WriteChain.Scan
