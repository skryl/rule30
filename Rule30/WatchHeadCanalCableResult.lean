import Rule30.WatchHeadCanalCableVeto

/-! An unbounded number of active generations with one physical
event on the first marked head and continuing negative executions. -/
namespace Rule30.SparseTag.Tide.Fixed
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state elapsed)
open ForwardLoom.Scale (detector)

variable (xs : Bits) (n : Nat) (b : Bool)

theorem observer :
    let q := clock xs n b
    detector.eventually q.x ↔ ∃i,q.RawReport (shape program) 3 i 0 :=
  (trace xs n b).sound.trans ((clock xs n b).rawObserver
    (p:=target) (w:=raw xs n b) (loaded xs n b) rfl)

theorem advancing (i : Nat) (h : b=true → i≤index xs.length n) :
    let q := clock xs n b
    let x := state program (raw xs n b) i
    let u := elapsed program (raw xs n b) i
    q.State x u ∧ q.parse (q.row u) (3*i) x.tape=true ∧
    ∃ t,0<t ∧ (∀ d,q.RawMove (shape program) (q.row u) d ↔ d=t) ∧
      u+t=elapsed program (raw xs n b) (i+1) ∧ q.State (CTS.next x) (u+t) := by
  apply Focus.Path.move (loaded xs n b) (w:=raw xs n b) rfl
  intro j l
  cases b
  · exact (sustained xs n j).1
  have a := h rfl
  exact steady xs n true j (fun k p => path xs n k (by omega))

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
  have e := (encoded xs n b).trans (actual xs n b).symm
  refine ⟨e,initialized xs n b,loaded xs n b,?_,?_,location xs n b,?_,?_⟩
  · rw [e]; exact (trace xs n b).sound
  · rw [e]; exact observer xs n b
  · rw [encoded]
    exact (iff_of_eq (congrArg (·=true) (headValue xs n b))).trans (qualified xs n b).symm
  intro u
  rw [encoded,length]
  exact (history xs n b u).trans (and_congr_right fun _ =>
    iff_of_eq (congrArg (·=true) (headValue xs n b).symm))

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
  have y := (result xs n true).mpr rfl
  rw [←actual] at y
  exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2,erased xs n,y,
    fun e => Bool.false_ne_true ((intervention xs n true).mp e).symm⟩

theorem continuing :
    let q := clock xs n false
    (∀i,¬q.RawReport (shape program) 3 i 0) ∧
    (∀i,∃j≥i,writes (state program (raw xs n false) j)) ∧
    ¬detector.eventually q.x ∧
    detector.eventually (Fork.cut q (address xs.length n+1) (time xs n)) := by
  have z := result xs n false
  rw [←actual] at z
  exact ⟨fun i u => (sustained xs n i).2 ((reports xs n false i).mp u),recurring xs n,
    fun u => Bool.false_ne_true (z.mp u),(intervention xs n false).mpr rfl⟩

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

theorem equalLength (ys : Bits) (m : Nat) (c : Bool)
    (e : size xs.length n = size ys.length m) (t : Nat)
    (i : Int) (l : t<(station (size xs.length n)).ticks)
    (h : i≤(station (size xs.length n)).point) :
    run (code.row (raw xs n b)) t i=run (code.row (raw ys m c)) t i := by
  rw [encoded,encoded,untouched _ _ _ t l i h,e]
  rw [e] at l h
  exact (untouched ys m c t l i h).symm

theorem releaseContrast :
    let s := station (size xs.length n)
    let x := code.row (raw xs n true)
    let y := code.row (raw xs n false)
    (∀t<s.ticks,∀i≤s.point,run x t i=run y t i) ∧
    run x s.ticks s.point=true ∧ run y s.ticks s.point=false := by
  refine ⟨fun t h i l => equalLength xs n true xs n false rfl t i h l,?_⟩
  rw [encoded,encoded]
  exact ⟨released ..,released ..⟩

end Rule30.SparseTag.Tide.Fixed
