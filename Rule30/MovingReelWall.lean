import Rule30.MovingReelCutoff
import Rule30.RoutingSync

/-! A period-two field at a known final time forces the same field
sufficiently far west in the initial row. A terminal high, with the
alternating field to its west, stays high forever. -/
namespace Rule30.MovingReel
open Routing.Sync (slide Strip Mark undo)

variable {x : Row} {t : Nat} {b : Int}

theorem wall.next (a : b%2=0) (h : ∀ i≤b,x i=wall i) :
    ∀ i≤b,step x i=wall i := by
  intro i l
  rw [step,localRule,h _ (by omega),h _ l]
  by_cases e : i%2=0
  · rw [wall,wall,decide_eq_true e,decide_eq_false (by omega)]
    rfl
  rw [h _ (by omega),wall,wall,wall,decide_eq_false e,decide_eq_true (by omega),
    decide_eq_true (by omega)]
  rfl

theorem wall.fixed (t : Nat) : run wall t=wall := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih]
    funext i
    exact wall.next (b:=2*(i/2+1)) (by omega) (fun _ _ => rfl) i (by omega)

theorem wall.mark (t : Nat) (i : Int) :
    ∃ j,i<j ∧ j≤i+2 ∧ Mark (slide (run wall t) 1) j := by
  let j := 2*(i/2+1)
  refine ⟨j,by unfold j;omega,by unfold j;omega,?_⟩
  rw [wall.fixed]
  unfold Mark slide
  rw [wall.fixed]
  unfold wall j
  exact ⟨decide_eq_false (by omega),decide_eq_true (by omega),decide_eq_false (by omega)⟩

theorem wall.back (h : ∀ i≤b,run x t i=wall i) :
    ∀ i≤b-5*↑t,x i=wall i := by
  induction t generalizing b with
  | zero => simpa [run] using h
  | succ t ih =>
    rw [show b-5*↑(t+1:Nat)=b-5-5*↑t by omega]
    apply ih
    intro i l
    obtain ⟨j,u,v,g⟩ := wall.mark t i
    have q (k : Int) (a : k<j+3) :
        slide (run x t) 1 k=slide (run wall t) 1 k := by
      rw [slide,slide,←run_add,←run_add,wall.fixed]
      exact h _ (by omega)
    have z : Strip (slide (run wall t) 1) (slide (run x t) 1)
        (slide (run wall t) 1) i (j+3) := ⟨q,fun k _ => q k⟩
    rw [←wall.fixed t]
    exact (undo z g (by omega)).same i u

theorem finiteSeed.field (a b c d e : Bool) (n : Nat) :
    (∀ i≤(-48520:Int)-5*↑(settled n),finiteSeed a b c d e n i=wall i) ∧
    (∀ i≥57,finiteSeed a b c d e n i=false) := by
  refine ⟨wall.back (finiteSeed.finish a b c d e n),?_⟩
  intro i l
  rw [finiteSeed,seedRow,layout,if_neg (by omega),if_neg (by omega)]

theorem finiteSeed.after (a b c d e : Bool) (n t : Nat) (l : settled n≤t) :
    run (finiteSeed a b c d e n) t (-48520)=true := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  have z (k : Nat) : ∀ i≤(-48520:Int),run (finiteSeed a b c d e n) (settled n+k) i=wall i := by
    induction k with
    | zero => rw [Nat.add_zero];exact finiteSeed.finish a b c d e n
    | succ k ih => rw [←Nat.add_assoc,run];exact wall.next (by decide) ih
  exact z k _ (by decide)

theorem signature.last : signature ⟨110255,by decide⟩=false := by
  have t := bright.last 4095 (by decide)
  exact t.trans (by decide)

theorem finiteSeed.before (a b c d e : Bool) (n t : Nat)
    (h : reports (finiteSeed a b c d e n) t) : t+110255<settled n := by
  apply Decidable.byContradiction
  intro e'
  have u := h ⟨110255,by decide⟩
  rw [signature.last,finiteSeed.after _ _ _ _ _ _ _ (by dsimp;omega)] at u
  contradiction

end Rule30.MovingReel
