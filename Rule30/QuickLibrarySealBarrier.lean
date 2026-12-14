import Rule30.QuickLibrarySealPlate
import Rule30.CenterMasks

/-!
Two consecutive rays on the period-nine background fix the next ray
at an interior tick. Check every assignment on its fourteen-cell cone
at once. The time and ray of the observed pair are arbitrary.
-/
namespace Rule30.Quick.Seven.Library.Seal
open Braid Plan.Packed

private abbrev L : Nat := 2^14

private def cube : Nat → Nat
  | 0 => 0
  | i+1 => join L i (cube i) (Center.Masks.zeroes 14 i ^^^ ones L)

private def planes : Nat → Nat
  | 0 => cube 14
  | t+1 => update L (planes t)

private def low (t : Nat) := planes t &&& ones L

private def high (t : Nat) := (planes t >>> L) &&& ones L

private def agrees (b : Bool) (a : Nat) := if b then a else a ^^^ ones L

private def guard (q t : Nat) :=
  let a := trace (q+t)
  let b := trace (q+t+56)
  let c := trace (q+t+16)
  let near := if c then ones L else agrees a (low t)
  near &&& agrees (a || b) (low t ||| high t)

private def pass (q : Nat) : Nat → Nat
  | 0 => ones L
  | t+1 => pass q t &&& guard q t

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checked (q : Fin 72) :
    (pass q.val 7 &&& agrees (!trace (q.val+2)) (low 2))=0 := by
  decide +revert +kernel

variable {u t n : Nat} {x : Row} {r : Int}

private theorem cube_bit (hu : u<L) (hn : n≤14) (i : Nat) (hi : i<n) :
    bit L (cube n) i u=u.testBit i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [cube]
    by_cases e : i<n
    · rw [join_left hu e]; exact ih (by omega) e
    rw [show i=n by omega,join_right (Nat.le_refl n),Nat.sub_self]
    have l : n<14 := by omega
    simp [bit,Nat.testBit_xor,Center.Masks.zeroes_bit l hu,hu]

private theorem lane (hu : u<L) (h : ∀ i : Nat, i<14 → u.testBit i=x (r+i))
    (s i : Nat) (le : i+2*s<14) : bit L (planes s) i u=moving x s (r+i) := by
  induction s generalizing i with
  | zero => rw [planes,cube_bit hu (by decide) i (by omega),moving_zero,h _ (by omega)]
  | succ s ih =>
    rw [planes,update_bit,ih _ (by omega),ih _ (by omega),ih _ (by omega),moving_step]
    unfold localRule
    rw [show r+↑(i+1)=r+↑i+1 by omega, show r+↑(i+2)=r+↑i+2 by omega]

private theorem agrees_bit (hu : u<L) (b : Bool) (a : Nat) :
    (agrees b a).testBit u=true ↔ a.testBit u=b := by
  cases b <;> simp [agrees,Nat.testBit_xor,hu]

private theorem filtered (hu : u<L) (h : ∀ i : Nat, i<14 → u.testBit i=x (r+i))
    (ok : ∀ s≤7, moving x s (r-1)=field (t+s) (r-1) ∧
      moving x s (r-2)=field (t+s) (r-2)) (hn : n≤7) :
    (pass (phase t r) n).testBit u=true := by
  induction n with
  | zero => simp [pass,hu]
  | succ n ih =>
    have left : (low n).testBit u=moving x n r := by
      rw [low,Nat.testBit_and,ones_bit,decide_eq_true hu,Bool.and_true]
      simpa [bit] using lane hu h n 0 (by omega)
    have right : (high n).testBit u=moving x n (r+1) := by
      rw [high,Nat.testBit_and,ones_bit,decide_eq_true hu,Bool.and_true,Nat.testBit_shiftRight]
      simpa [bit] using lane hu h n 1 (by omega)
    obtain ⟨a,b⟩ := ok n (by omega)
    obtain ⟨c,d⟩ := ok (n+1) hn
    rw [moving_step,a,←Nat.add_assoc,tick,show r-1+1=r by omega,
      show r-1+2=r+1 by omega,Bool.xor_right_inj,later,following] at c
    rw [moving_step,b,←Nat.add_assoc,tick,show r-2+1=r-1 by omega,
      show r-2+2=r by omega,a,Bool.xor_right_inj,previous,later] at d
    rw [pass,Nat.testBit_and,ih (by omega),Bool.true_and,guard]
    rw [Nat.testBit_and,Bool.and_eq_true,agrees_bit hu,Nat.testBit_or,left,right]
    refine ⟨?_,c⟩
    split
    · rw [ones_bit,decide_eq_true hu]
    next e =>
      have f : trace (phase t r+n+16)=false := Bool.eq_false_iff.mpr e
      rw [agrees_bit hu,left]
      simpa [f] using d

theorem barrier (x : Row) (t : Nat) (r : Int)
    (ok : ∀ s≤7, moving x s (r-1)=field (t+s) (r-1) ∧
      moving x s (r-2)=field (t+s) (r-2)) :
    moving x 2 r=field (t+2) r := by
  let u := pack (fun i => x (r+i)) 14
  have hu : u<L := pack_lt _ _
  have h (i : Nat) (hi : i<14) : u.testBit i=x (r+i) := by simp [u,pack_bit,hi]
  have a := filtered hu h ok (n:=7) (by decide)
  have b : (low 2).testBit u=moving x 2 r := by
    rw [low,Nat.testBit_and,ones_bit,decide_eq_true hu,Bool.and_true]
    simpa [bit] using lane hu h 2 0 (by decide)
  have c := checked ⟨phase t r,phase_lt _ _⟩
  dsimp only at c
  rw [later]
  apply Decidable.byContradiction
  intro e
  have d : (agrees (!trace (phase t r+2)) (low 2)).testBit u=true := by
    rw [agrees_bit hu,b]
    cases f : moving x 2 r <;> cases g : trace (phase t r+2) <;> simp [f,g] at e ⊢
  have y := congrArg (fun z : Nat => z.testBit u) c
  simp [Nat.testBit_and,a,d] at y

end Rule30.Quick.Seven.Library.Seal
