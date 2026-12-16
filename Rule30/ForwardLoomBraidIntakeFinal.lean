import Rule30.ForwardLoomBraidCopies

/-! A single-cell contrast for arbitrary opcodes and every continuation
formed of vacancy pairs followed by occupied commands. In the quiet case
each occupied command really adds the nonempty four-symbol word. -/
namespace Rule30.ForwardLoom.Braid.Intake
open Seam

variable {X : Row} {f : Key} {a b : Bool} {m n : Nat}
variable (h : Prepared X f a b (Rejoin.series m n))
include h

theorem Prepared.both :
    let Y := Recall.reverseAt (run X 12) 108
    run X 12 109=evaluate f a b ∧
    (evaluate f a b=true → firstGap X (174+40*m) ∧ ¬doubleLow Y) ∧
    (evaluate f a b=false → (∀j,beat X j=true) ∧ firstGap Y (162+40*m)) := by
  have t := h.intervene
  have r := Rejoin.named (!(evaluate f a b)) m n
  refine ⟨h.start.1.physical,?_,?_⟩
  · intro e
    rw [if_neg (by simp [e])] at r
    exact ⟨h.series.1 e,(t.quiet r).1⟩
  intro e
  rw [if_pos (by simp [e])] at r
  rw [show 162+40*m=2*71+date (2*m) by unfold date shift;omega]
  exact ⟨(h.series.2 e).2,(t.loud r).1⟩

theorem Prepared.writes (e : evaluate f a b=false) (j : Nat) (l : j<n) :
    let w := Rejoin.series m n
    let v := List.replicate (n-j-1) true
    let t := Rejoin.tagTime false (Rejoin.series m j) (true::v) j
    let s := Rejoin.source false w
    let Y := run X (174+40*m+20*j)
    returned Y=Seam.loop ∧ returned Y=issued (Seam.after s (t+1)) ∧
      Seam.after s (t+4)=entry true v (j+1) := by
  have c : Rejoin.series m j++true::List.replicate (n-j-1) true=Rejoin.series m n := by
    rw [Rejoin.series,Rejoin.series,List.append_assoc,←List.replicate_succ]
    have k (a b : Nat) : List.replicate a true++List.replicate b true=
        List.replicate (a+b) true := by
      induction a with
      | zero => simp
      | succ a ih => rw [List.replicate_succ,List.cons_append,ih,Nat.succ_add,List.replicate_succ]
    rw [k,show j+(n-j-1+1)=n by omega]
  have z := h.joined.1
  rw [e,←c] at z
  have q := Joined.writes (Rejoin.many m j) z rfl
  have u : 154+(20*(Rejoin.series m j).length+20)=174+40*m+20*j := by
    simp [Rejoin.series,zeros];omega
  dsimp only at q
  rw [←run_add,c,u] at q
  exact q

end Rule30.ForwardLoom.Braid.Intake
