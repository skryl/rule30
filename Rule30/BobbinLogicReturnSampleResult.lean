import Rule30.BobbinLogicReturnSampleProgram

/-! A successful finite audit would suffice for unbounded exhaustion
equivalence. This proves the audit criterion without assuming that a
suitable controller table exists. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Sample
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

variable {Q : Type} {f : Store Q} {p : Q → Two.Instr Q}

theorem eventually {s : State} {k : Nat} (g : (turns s k).ones=[]) (m : Nat) :
    (turns s (k+m)).ones=[] := by
  induction m with
  | zero => exact g
  | succ m ih => rw [Nat.add_succ,turns,turn,ih];rfl

theorem detects (h : Valid f p) (s : Two.Config Q) (k : Nat)
    (g : (turns (f.state s) k).ones=[]) : Halts (Two.step p) (Two.stopped p) s := by
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    by_cases e : Two.stopped p s
    · exact ⟨0,e⟩
    obtain ⟨n,j,z,a⟩ := live h s e
    have m : 0<k := by
      cases k
      · exact False.elim (n g)
      · exact Nat.zero_lt_succ _
    have r := eventually g (j-k)
    rw [show k+(j-k)=j+(k-j) by omega,turns.add,a] at r
    obtain ⟨d,b⟩ := ih (k-j) (by omega) _ r
    exact ⟨d+1,b⟩

theorem drains_iff (h : Valid f p) (s : Two.Config Q) :
    drains (f.state s) ↔ Halts (Two.step p) (Two.stopped p) s := by
  constructor
  · rintro ⟨k,g⟩
    exact detects h _ k g
  rintro ⟨k,g⟩
  induction k generalizing s with
  | zero => exact halt h s g
  | succ k ih =>
    by_cases e : Two.stopped p s
    · exact halt h s e
    obtain ⟨_,j,_,a⟩ := live h s e
    rw [Depth.drop _ j,a]
    exact ih _ g

def install (f : Store Q) (s : Two.Config Q) : Word :=
  Energy.literal (f.state s).write (f.state s).ones

theorem source_iff (h : Valid f p) (s : Two.Config Q) :
    (∃i,line source (install f s) i=[]) ↔ Halts (Two.step p) (Two.stopped p) s := by
  rw [Fifo.halt,install,Energy.install]
  exact drains_iff h _

def audit (r : Two.CM.Table) (f : Store (Two.CM.Label r)) : Bool :=
  (List.finRange (r.length+1)).all fun q => ok f q (Two.CM.program r q)

theorem cm2 (r : Two.CM.Table) {f : Store (Two.CM.Label r)}
    (h : audit r f=true) (s : Two.CM.State) :
    (∃i,line source (install f (Two.CM.start r s)) i=[]) ↔ Two.CM.Terminates r s := by
  have g : Valid f (Two.CM.program r) := by
    intro q
    exact List.all_eq_true.mp h q (by rw [List.finRange,List.mem_ofFn];exact ⟨q,rfl⟩)
  exact (source_iff g _).trans ((Two.CM.correct r s).trans (Two.CM.partialRun r s))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Sample
