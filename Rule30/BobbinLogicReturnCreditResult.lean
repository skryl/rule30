import Rule30.BobbinLogicReturnCreditStep

/-! A sufficient set of equations with extra material on both
boundaries of each register. No solutions for universal programs
are assumed. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Credit
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false

variable {Q : Type} {p : Q → Two.Instr Q} {r : Known Q} {f g : Format}

theorem Valid.invariant (h : Valid f g p r) : Cycle.Invariant p (showing f g r) := by
  constructor
  · rintro s z ⟨a,m,e⟩ v
    have t := e.2.symm
    rw [v] at t
    exact Nat.ne_of_gt (productive (h _ _ m) s.x s.y) t.vanishes
  · rintro s z ⟨a,m,e⟩ t
    obtain ⟨v,j,n⟩ := step (h _ _ m) t
    exact ⟨v,j,(e.future 50).trans n⟩
  rintro s z ⟨a,m,e⟩ t
  have k := h _ _ m
  unfold Two.stopped at t
  rw [t,rule] at k
  have w := (e.future 50).trans (k.quit _ _)
  change (turn (turns z 50)).ones=[]
  exact (show Same (turns z 50).ones [] from w.2).blank (turns z 50).write

def input (f g : Format) (a : Frame) (x y : Nat) := Energy.literal 0 (field f g a x y).ones

theorem Valid.correct (h : Valid f g p r) (s : Two.Config Q) {a : Frame} (e : r s.pc a) :
    (∃t,line source (input f g a s.x s.y) t=[]) ↔ Halts (Two.step p) (Two.stopped p) s := by
  rw [Fifo.halt,input,Energy.install]
  exact h.invariant.correct ⟨a,e,Alike.refl _⟩

theorem Valid.cm2 (p : Two.CM.Table) {r : Known (Two.CM.Label p)}
    (h : Valid f g (Two.CM.program p) r) (s : Two.CM.State) {a : Frame}
    (e : r (Two.CM.start p s).pc a) :
    (∃t,line source (input f g a s.x s.y) t=[]) ↔ Two.CM.Terminates p s :=
  (h.correct (Two.CM.start p s) e).trans
    ((Two.CM.correct p s).trans (Two.CM.partialRun p s))

theorem selfPush {f : Format} {a k : Nat} (h : push f a a k) :
    a=0 ∧ k=f.nonzero.toNat := by
  unfold push at h
  have : f.nonzero.toNat≤1 := by cases f.nonzero <;> decide
  omega

theorem selfTake {f : Format} {a k : Nat} : pull f a a k true ↔ k=4*a := by
  simp only [pull,if_true]
  omega

theorem selfZero {f : Format} {a k : Nat} :
    pull f a a k false ↔ k=4*(a+f.reserve)+(!f.nonzero).toNat := by
  rw [pull,if_neg (by decide)]
  omega

theorem selfStay {a k : Nat} : stay a a k ↔ k=0 := by unfold stay; omega

/-- Testing an empty counter may emit as many zeros as desired in
the specified congruence class, while keeping the count unchanged. -/
theorem recharge (f : Format) (a : Nat) :
    f.reserve+a+(4*(a+f.reserve)+(!f.nonzero).toNat)=amount f a 0 :=
  tested (selfZero.mpr rfl)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Credit
