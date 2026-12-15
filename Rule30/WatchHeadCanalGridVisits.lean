import Rule30.WatchHeadCanalGridSource

/-! Address every possible first generated mark. A zero at a visit
continues to the next one without adding a letter. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Grid
open Compass.Pulse (Word)
open Edge (detector)
variable {w : Word} {j : Nat}

theorem generated (h : ready w j) (l : j<w.length) :
    ∃ b v, w[j]?=some b ∧ Span (initial (output w)) (3*j+2) (visit (b::v)) 0 ∧
      3*j+3+v.length=3*w.length := by
  induction j generalizing w with
  | zero =>
    cases w with
    | nil => contradiction
    | cons b w =>
      refine ⟨b,output w,rfl,⟨rfl,rfl,rfl⟩,?_⟩
      rw [List.length_cons,(size w).2];omega
  | succ j ih =>
    cases w with
    | nil => contradiction
    | cons b w =>
      cases b
      · have r : ready w j := fun i q => Nat.le_of_succ_le_succ (h _ (.tail q))
        obtain ⟨b,v,g,e,f⟩ := ih r (by simp at l;exact l)
        have p : Span (initial (output (false::w))) 3 (initial (output w)) 0 := by
          simp [Span,initial,output,CTS.initial,iterateSource,quiet,tally,grow,CTS.next,goal,prog]
          <;> rfl
        refine ⟨b,v,g,?_,by rw [List.length_cons];omega⟩
        rw [show 3*(j+1)+2=3+(3*j+2) by omega]
        exact join p e
      have := h 0 (.head w)
      omega

theorem history (h : ready w j) (l : j<w.length) :
    ∃ b v, w[j]?=some b ∧
      Span (source w) (turn w.length j) (visit (b::v)) (3*w.length) ∧
      turn w.length j+1+v.length=12*w.length := by
  obtain ⟨b,v,g,e,f⟩ := generated h l
  refine ⟨b,v,g,?_,by unfold turn;omega⟩
  rw [turn,Nat.add_assoc]
  exact join (generation w) e

theorem aligned (h : ready w j) (l : j<w.length) :
    let y := iterateSource CTS.next (source w) (turn w.length j)
    y.phase=goal.mark ∧ y.tape.head?=w[j]? ∧
    (goal.marked y ↔ detector.fires (run (board w) (time w.length j))) := by
  obtain ⟨b,v,g,e,_⟩ := history h l
  dsimp only
  rw [e.1,g,request h,g]
  exact ⟨rfl,rfl,fun f => f.2,fun f => ⟨rfl,f⟩⟩

theorem readyAt (h : First w j) : ready w j := by
  intro i q
  apply Classical.byContradiction
  intro g
  have e := h.earlier (by omega : i<j)
  rw [q.hit.1] at e
  contradiction

theorem now (h : First w j) :
    goal.marked (iterateSource CTS.next (source w) (turn w.length j)) :=
  (aligned (readyAt h) h.hit.2).2.2.mpr (active h)

theorem noOne (s : CTS.Config prog) (i : Nat) (q : true∉s.tape) :
    ¬goal.marked (iterateSource CTS.next s i) := by
  induction i generalizing s with
  | zero => exact fun r => q (List.mem_of_mem_head? r.2)
  | succ i ih =>
    apply ih
    rw [CTS.next]
    split
    · exact q
    rename_i a v t
    simp [t] at q
    cases a <;> simp_all

theorem absent (h : true∉w) : ¬marked w := by
  have g : true∉output w := by
    induction w with
    | nil => simp [output]
    | cons a v ih =>
      cases a
      · simp [output,ih (by simpa using h)]
      simp at h
  rintro ⟨i,r⟩
  by_cases e : i<9*w.length
  · exact (passing (generation w).2.1 e).2 r
  rw [show i=9*w.length+(i-9*w.length) by omega,Latch.Scan.add,(generation w).1] at r
  exact noOne _ _ g r

theorem sourceAnswer (w : Word) : marked w ↔ true∈w := by
  constructor
  · exact fun p => Classical.byContradiction fun e => absent e p
  intro h
  obtain ⟨j,e⟩ := (occurs w).mp h
  exact ⟨_,now e⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Grid
