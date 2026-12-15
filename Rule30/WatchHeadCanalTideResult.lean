import Rule30.WatchHeadCanalTideDepth

/-! An unbounded number of active generations with one physical
event on the first marked head and continuing negative executions. -/
namespace Rule30.SparseTag.Tide
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state)
open ForwardLoom.Scale (detector)

variable (xs : Bits) (n : Nat) (b : Bool)

def writes (s : State) := s.tape.head?=some true ∧ program.rules s.phase≠[]

private theorem shorter (s : State) (a : ¬CTS.halted s) (u : ¬writes s) :
    (CTS.next s).tape.length+1=s.tape.length := by
  cases h : s.tape with
  | nil => exact False.elim (a h)
  | cons x w =>
    cases x
    · simp [CTS.next,h]
    have e : program.rules s.phase=[] := by
      exact Classical.byContradiction fun q => u ⟨by rw [h];rfl,q⟩
    simp [CTS.next,h,e]

theorem recurring (i : Nat) : ∃j≥i,writes (state program (raw xs n false) j) := by
  apply Classical.byContradiction
  intro h
  let f := state program (raw xs n false)
  have a (k : Nat) : (f (i+k)).tape.length+k=(f i).tape.length := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have u := shorter (f (i+k)) (sustained xs n _).1
        (fun w => h ⟨i+k,by omega,w⟩)
      have p : f (i+(k+1))=CTS.next (f (i+k)) := Focus.Path.successor _ _ _
      rw [p]
      omega
  have := a ((f i).tape.length+1)
  omega

theorem works :
    let w := raw xs n b
    let x := code.row w
    let q := clock xs n b
    let t := time xs n
    let k := index xs.length n
    x=q.x ∧ Record.simulation.Rel (CTS.initial program w) x ∧
    q.Loaded program ∧
    (detector.eventually x ↔ Reaches (CTS.initial program w)) ∧
    (detector.eventually x ↔ ∃i,q.RawReport (shape program) 3 i 0) ∧
    q.tap (3*k+1)+↑t=mouth xs n ∧
    (run x t (mouth xs n)=true ↔ q.Mark program.size 3 (q.row (age xs n))) ∧
    (∀u,detector.fires (run x u) ↔ u=report w.length ∧ run x t (mouth xs n)=true) := by
  refine ⟨encoded xs n b,initialized xs n b,loaded xs n b,detects xs n b,?_,location xs n b,?_,?_⟩
  · rw [encoded];exact observer xs n b
  · rw [encoded]
    exact (iff_of_eq (congrArg (·=true) (contact xs n b))).trans (qualified xs n b).symm
  intro u
  rw [encoded,length]
  exact (history xs n b u).trans (and_congr_right fun _ =>
    iff_of_eq (congrArg (·=true) (contact xs n b).symm))

theorem veto :
    let q := clock xs n true
    let i := index xs.length n
    let t := time xs n
    q.RawReport (shape program) 3 i 0 ∧
    (∀j<i,¬q.RawReport (shape program) 3 j 0) ∧
    Age.Run program q 0 i (age xs n) ∧
    q.Mark program.size 3 (q.row (age xs n)) ∧
    ¬q.Mark program.size 3 (Fork.viewed q (3*i+1) t 0) ∧
    detector.eventually q.x ∧ ¬detector.eventually (Fork.cut q (3*i+1) t) := by
  have a := first xs n
  exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2,erased xs n,(result xs n true).mpr rfl,
    fun e => Bool.false_ne_true ((intervention xs n true).mp e).symm⟩

theorem continuing :
    let q := clock xs n false
    (∀i,¬q.RawReport (shape program) 3 i 0) ∧
    (∀i,∃j≥i,writes (state program (raw xs n false) j)) ∧
    ¬detector.eventually q.x ∧
    detector.eventually (Fork.cut q (address xs.length n+1) (time xs n)) :=
  ⟨fun i u => (sustained xs n i).2 ((reports xs n false i).mp u),recurring xs n,
    fun u => Bool.false_ne_true ((result xs n false).mp u),(intervention xs n false).mpr rfl⟩

theorem batchAt (D d : Nat) (a : d≤D) :
    let N := batch xs.length D
    let w := word xs D d b
    let q := clock (extend xs D d) (levels d) b
    w.length=N ∧ (code.data w).length=extent N ∧
    (b=true → q.RawReport (shape program) 3 (date N d) 0 ∧
      (∀j<date N d,¬q.RawReport (shape program) 3 j 0) ∧
      state program w (date N d)=atPhase 3 finalTape) ∧
    (∀t,detector.fires (run (code.row w) t) ↔ t=report N ∧ b=true) := by
  refine ⟨widthAt xs D d b a,?_,?_,?_⟩
  · rw [word,(footprint ..).2,batchSize _ _ _ a]
  · intro h
    subst b
    have f := first (extend xs D d) (levels d)
    dsimp only at f
    rw [dateEq xs D d a] at f
    exact ⟨f.1,f.2.1,finalState xs D d a⟩
  intro t
  rw [word,encoded,history,batchSize _ _ _ a]

end Rule30.SparseTag.Tide
