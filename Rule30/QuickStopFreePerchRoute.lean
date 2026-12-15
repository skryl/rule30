import Rule30.QuickStopFreePerchEnd

/-! Forward accessibility from the last observation and backward
compatibility with the next observation suffice for each menu. -/
namespace Rule30.Quick.Stop.Free.Port.Perch
open Fresh

def idx (j z : Nat) := (deck j).slot z - 1

def Fits (j z : Nat) :=
  (deck j).slot z=idx j z+1 ∧ idx j z<(deck j).count ∧ (deck j).get (idx j z)=z

instance (j z : Nat) : Decidable (Fits j z) := by unfold Fits;infer_instance

set_option maxRecDepth 5000
set_option maxHeartbeats 50000000

private theorem charts : ∀ j : Fin 33, ∀ z : Fin 128,
    (forward j.val).testBit z.val=true → ∀ h : Fin 2,
    let y := out (j.val%11) z.val h.val
    (slot (j.val+1)≠11 → (forward (slot (j.val+1))).testBit y=true) ∧
    ((deck (slot (j.val+1))).slot y≠0 → Fits j.val z.val) := by
  decide +kernel

def Track (x : Row) :=
  Primed x ∧ (∀ i<7,issued x i=false) ∧
    ∀ j<4,operand (run x (11+22*j))=42

variable {x : Row} {t : Nat}

theorem bound (t : Nat) : slot t<33 := by unfold slot;split <;> omega

theorem next (t : Nat) : slot (slot t+1)=slot (t+1) := by
  unfold slot
  split <;> split <;> try split
  all_goals omega

theorem phase (t : Nat) : slot t%11=t%11 := by unfold slot;split <;> omega

theorem Track.drive (a : Track x) (l : t<77) :
    run x t 20=(0x66f:Nat).testBit (slot t%11) := by
  rw [phase]
  exact congrArg Prod.snd (Lead.through a.1 a.2.1 (t:=t) (by unfold Lead.date;omega))

theorem Track.visit (a : Track x) (l : t≤77) :
    (forward (slot t)).testBit (operand (run x t))=true := by
  induction t with
  | zero =>
    have p : ∀ i : Fin 128,(forward (slot 0)).testBit i.val=true := by decide +kernel
    exact p ⟨_,operand_lt _⟩
  | succ t ih =>
    by_cases h : slot (t+1)=11
    · have q : t+1=11+22*((t+1-11)/22) := by
        unfold slot at h
        split at h <;> omega
      rw [h,q,a.2.2 _ (by omega)]
      decide
    have v := (charts ⟨_,bound t⟩ ⟨_,operand_lt _⟩ (ih (by omega))
      ⟨window (run x t) 28 15%2,Nat.mod_lt _ (by decide)⟩).1
    dsimp only at v
    rw [next] at v
    rw [run,out_row (a.drive (by omega)) (by decide : 0<15)]
    exact v h

theorem Track.route (a : Track x) (l : t≤77) : Fits (slot t) (operand (run x t)) := by
  have u (r t : Nat) (m : t+r=77) : Fits (slot t) (operand (run x t)) := by
    induction r generalizing t with
    | zero =>
      rw [show t=77 by omega,a.2.2 3 (by decide)]
      decide
    | succ r ih =>
      have y := (ih (t+1) (by omega)).1
      have v := (charts ⟨_,bound t⟩ ⟨_,operand_lt _⟩ (a.visit (by omega : t≤77))
        ⟨window (run x t) 28 15%2,Nat.mod_lt _ (by decide)⟩).2
      dsimp only at v
      rw [next,←out_row (a.drive (by omega)) (by decide : 0<15),←run] at v
      apply v; rw [y];omega
  exact u (77-t) t (by omega)

end Rule30.Quick.Stop.Free.Port.Perch
