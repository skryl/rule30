import Rule30.CopperGuardOctaveDecision

/-! Across the eight possible alignments of the western Quick
cap, the first adjacent zeros must end by tick twelve. If the cap
starts at its usual phase zero, the verdict is already exact at
tick eight. These bounds concern this detector only. -/
namespace Rule30.Copper.GuardOctave
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick (wall clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option Elab.async false


variable {x : Row} {p t : Nat}

private theorem excludes : ∀i : Fin 4,
    Moves all i.val (wait i.val) (all ^^^ pending) := by decide +kernel

theorem early (h : Cap x p) (e : p<4) (r : run x (wait p) 1=false) :
    delay (run x (wait p))=false := by
  have v := (excludes ⟨p,e⟩).apply h.opening.1 (masks _).2.2.2.2.2
  have q := (masks (run x (wait p))).2.2.2.2.2
  rw [SetAt,Nat.testBit_xor] at v
  rw [SetAt] at q
  rw [q] at v
  cases y : delay (run x (wait p))
  · rfl
  have z := (masks _).2.2.1.mpr ⟨r,y⟩
  rw [SetAt] at z
  rw [z] at v
  contradiction

theorem bounded (h : Cap x p) (r : FirstPair x 0 t) : t≤12 := by
  have d := (exactTime h).mp r
  simp only [verdict] at d
  split at d
  · have := Option.some.inj d
    unfold wait at this
    omega
  next u =>
    split at d
    next e =>
      have l : 4≤p%8 := by
        apply Nat.le_of_not_gt
        intro v
        have k := early (h.phase (q:=p%8) (by omega)) v
        rw [show wait (p%8)=wait p by simp [wait]] at k
        have y := k (Bool.eq_false_iff.mpr u)
        rw [y] at e
        contradiction
      have := Option.some.inj d
      unfold wait at this
      omega
    contradiction

def immediate (v : Nat) :=
  !v.testBit 0 && !v.testBit 1 && v.testBit 2 && v.testBit 3 &&
    (v.testBit 4 || v.testBit 5)

private theorem zeroMask : ∀v : Fin 128,
    (pull 0 7 high).testBit v.val=immediate v.val ∧
    ((pull 0 7 low).testBit v.val=true ↔ immediate v.val=false) ∧
    (immediate v.val=false → (pull 0 8 ready).testBit v.val=true) := by
  decide +kernel

theorem usual (h : Cap x 0) :
    (immediate (plate x)=true ↔ FirstPair x 0 8) ∧
    (immediate (plate x)=false ↔ Quiet x) ∧
    (Quiet x → Armed (run x 8)) := by
  obtain ⟨a,b,r⟩ := zeroMask ⟨plate x,short ..⟩
  dsimp only at a b r
  have u : Stable x 0 7 := h.opening.1
  cases q : immediate (plate x)
  · have k := (masks _).1.mp (transfer u (b.mpr q))
    have y : Stable x 0 8 := by
      apply h.stable
      intro i l f
      rwa [show i=7 by omega]
    have z : Armed (run x 8) :=
      ⟨(y 8 (by decide)).phase (by decide),(masks _).2.2.2.2.1.mp (transfer y (r q))⟩
    have v := y.forever z.quiet
    exact ⟨⟨fun e => by contradiction,fun e => False.elim (v _ e.1)⟩,
      ⟨fun _ => v,fun _ => rfl⟩,fun _ => z⟩
  have k := (masks _).2.1.mp (transfer u (a.trans q))
  have y := u.event (by decide) k
  exact ⟨⟨fun _ => y,fun _ => rfl⟩,
    ⟨fun e => by contradiction,fun v => False.elim (v _ y.1)⟩,
    fun v => False.elim (v _ y.1)⟩

end Rule30.Copper.GuardOctave
