import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveGate

/-! The controller reuses the bit it actually stored, alternating
the two phases of the generated NOR forever. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live
open Carrier (ray)

def stored (q : Bool) (n : Nat) := if (n+1)%4≤1 then q else !q

theorem next (q : Bool) (n : Nat) :
    stored q (n+1)=toggle (turn (n+1)) (stored q n) := by
  simp only [stored,toggle,turn,decide_eq_true_eq]
  split <;> split <;> split <;> first | rfl | exact Bool.not_not _ | exact (Bool.not_not _).symm | omega

variable {x : Row} {q b : Bool}

theorem during (h : present x b) (s : loaded (ray x 32) q) (t : Nat) (l : t≤rest) :
    interior (ray (ray x 32) t) (ray (tape (ref q)) t) := by
  apply step (k:=58287) s
  intro u a
  have f := (samePrefix q).after u
  rw [port,port,←Carrier.add,Prod.mk.injEq]
  have g : port x (32+u)=port (tape low) u := by
    rw [h _ (by unfold span;omega),shape,if_neg (by omega),Nat.add_sub_cancel_left]
  rw [port,port,Prod.mk.injEq] at g
  exact ⟨g.1.trans (f _ (by decide)),g.2.trans (f _ (by decide))⟩

theorem returned (h : present x b) (s : loaded (ray x 32) q) :
    loaded (ray x span) q := by
  intro i l r
  rw [span,Carrier.add,during h s rest (Nat.le_refl _) _ l r]
  have a : i.toNat<dest q := by have := range q;omega
  have f := sample q 171052 _ a
  change ray (tape (ref q)) rest (↑i.toNat)=_ at f
  simpa [Int.toNat_of_nonneg (by omega : 0≤i)] using f

theorem dwell (h : present x b) (s : loaded (ray x 32) q) : Valid (ray x 32) q 0 :=
  ⟨fun t _ l => during h s t l _ (by decide) (by decide),
    fun t _ l => during h s t l _ (by decide) (by decide)⟩

theorem every (c d : Bool) (e : Row) (n : Nat) :
    loaded (release (pins c d e) n) (stored (nor c d) n) := by
  induction n with
  | zero =>
    rw [release,Nat.mul_zero,Nat.zero_add]
    exact launch _ _ _
  | succ n ih =>
    rw [release_eq] at ih
    have f := returned (current _ _ _ n) ih
    rw [release_eq,next]
    refine reload ?_ (current _ _ _ _)
    rw [again]
    exact f

theorem ready (c d : Bool) (e : Row) (n : Nat) :
    loaded (board (pins c d e) (n+1)) (stored (nor c d) n) := by
  have f := every c d e n
  rw [release_eq] at f
  rw [again]
  exact returned (current _ _ _ _) f

theorem valid (c d : Bool) (e : Row) (n : Nat) :
    Valid (release (pins c d e) n) (stored (nor c d) n) 0 := by
  have f := every c d e n
  rw [release_eq] at f ⊢
  exact dwell (current _ _ _ _) f

theorem address (c d : Bool) (e : Row) (n : Nat) :
    selectAt (pins c d e) n (dest (stored (nor c d) n)) := firstFlip (valid c d e n)

theorem actual (c d : Bool) (e : Row) (n : Nat) :
    let x := pins c d e
    release x (n+1) 58287=toggle (turn (n+1)) (board x (n+1) 58287) ∧
    selectAt x (n+1) (dest (release x (n+1) 58287)) := by
  dsimp only
  rw [read (every c d e (n+1)),read (ready c d e n)]
  exact ⟨next _ _,address c d e _⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live
