import Rule30.WatchHeadCanalBarsReject

/-! Exact raw moves and report indices, including the two genuine
writes of an active flag, its subsequent consumption and the
first generated marked tape. Every negative keeps writing. -/
namespace Rule30.SparseTag.Square.Bars
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state elapsed)
open Column.Heartbeat (lost pulse breaks)
open Pivot (domain)
open Tide (writes)
set_option maxRecDepth 4500

variable (n : Nat) (xs w : Bits) (p : domain n w)
include p

theorem observer :
    let q := clock n xs w
    Prefix.alarm.eventually q.x ↔ ∃i,q.RawReport (shape program) 3 i 0 :=
  (trace n xs w p).sound.trans ((clock n xs w).rawObserver (p:=target) (w:=input xs w)
    (loaded n xs w) (initialRank n xs w p))

theorem reports (i : Nat) :
    (clock n xs w).RawReport (shape program) 3 i 0 ↔ Mark (state program (input xs w) i) :=
  ((clock n xs w).rawMarkedStep (p:=target) (loaded n xs w)
    ((clock n xs w).start (initialRank n xs w p)) i).symm

theorem advancing (i : Nat) (h : w=intact n → i≤indexAt n xs) :
    let q := clock n xs w
    let x := state program (input xs w) i
    let u := elapsed program (input xs w) i
    q.State x u ∧ q.parse (q.row u) (3*i) x.tape=true ∧
    ∃ t,0<t ∧ (∀ d,q.RawMove (shape program) (q.row u) d ↔ d=t) ∧
      u+t=elapsed program (input xs w) (i+1) ∧ q.State (CTS.next x) (u+t) := by
  apply Focus.Path.move (loaded n xs w) (initialRank n xs w p)
  intro j l
  by_cases e : w=intact n
  · subst w
    have a := h rfl
    exact steady n xs (.inl (.inl rfl)) j (fun k v => path n xs k (by omega))
  exact live n xs w p e _

omit p in
theorem generatedFirst :
    let q := clock n xs (intact n)
    q.RawReport (shape program) 3 (indexAt n xs) 0 ∧
    (∀j<indexAt n xs,¬q.RawReport (shape program) 3 j 0) ∧
    Age.Run program q 0 (indexAt n xs) (epoch n xs) ∧
    q.Mark program.size 3 (q.row (epoch n xs)) := by
  have d : domain n (intact n) := .inl (.inl rfl)
  have r := (reports n xs _ d _).mpr (marked n xs)
  refine ⟨r,fun j h e => (path n xs j h).2 ((reports n xs _ d j).mp e),?_⟩
  obtain ⟨u,g,z⟩ := Age.raw (loaded n xs _) r
  have a := g.edge (initialRank n xs _ d)
  change launch 0 (input xs (intact n))+u=launch (addressAt n xs.length (highs xs))
    (state program (input xs (intact n)) (indexAt n xs)).tape at a
  rw [generated] at a
  have h : u=epoch n xs := Nat.add_left_cancel (a.trans (arrival n xs).symm)
  rw [←h]
  exact ⟨g,z⟩

omit p in
theorem firstGeneration :
    let q := clock n xs (intact n)
    let i := extent n xs.length
    let u := elapsed program (input xs (intact n)) i
    let y := stage (tokens xs) (3*armSize n) (armSize n)
    i<indexAt n xs ∧ u<epoch n xs ∧ q.State y u ∧ q.parse (q.row u) (3*i) y.tape=true := by
  have l : extent n xs.length<indexAt n xs := by
    have := late n xs.length (highs xs);unfold indexAt;omega
  have d : domain n (intact n) := .inl (.inl rfl)
  have f := advancing n xs _ d _ (fun _ => Nat.le_of_lt l)
  have e : state program (input xs (intact n)) (extent n xs.length)=
      stage (tokens xs) (3*armSize n) (armSize n) := by rw [←expand];exact (initial n xs).1
  dsimp only at f ⊢
  rw [e] at f
  refine ⟨l,?_,f.1,f.2.1⟩
  rw [ageEq]
  exact Focus.Path.earlier (loaded n xs _) (initialRank n xs _ d) (path n xs).live l

theorem parsed :
    let q := clock n xs w
    q.Mark program.size 3 (q.row (epoch n xs)) ↔ w=intact n := by
  constructor
  · rintro ⟨j,v,_,g⟩
    exact Classical.byContradiction fun e =>
      Bool.false_ne_true ((rejected n xs w p e j true v).symm.trans g)
  rintro rfl
  exact (generatedFirst n xs).2.2.2

omit p in
private theorem shorter (s : State) (a : ¬CTS.halted s) (u : ¬writes s) :
    (CTS.next s).tape.length+1=s.tape.length := by
  cases h : s.tape with
  | nil => exact False.elim (a h)
  | cons x v =>
    cases x
    · simp [CTS.next,h]
    have e : program.rules s.phase=[] := by
      exact Classical.byContradiction fun q => u ⟨by rw [h];rfl,q⟩
    simp [CTS.next,h,e]

theorem recurring (e : w≠intact n) (j : Nat) :
    ∃k≥j,writes (state program (input xs w) k) := by
  apply Classical.byContradiction
  intro h
  let f := state program (input xs w)
  have a (k : Nat) : (f (j+k)).tape.length+k=(f j).tape.length := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have u := shorter (f (j+k)) (live n xs w p e _) (fun v => h ⟨j+k,by omega,v⟩)
      have g : f (j+(k+1))=CTS.next (f (j+k)) := Focus.Path.successor _ _ _
      rw [g];omega
  have := a ((f j).tape.length+1)
  omega

theorem continuing (e : w≠intact n) :
    let q := clock n xs w
    (∀k,¬q.RawReport (shape program) 3 k 0) ∧
    (∀k,∃j≥k,writes (state program (input xs w) j)) ∧
    (∀t,run q.x t 2=pulse t) ∧ ¬Prefix.alarm.eventually q.x := by
  refine ⟨fun k l => e ((source n xs p).mp ⟨k,(reports n xs w p k).mp l⟩),recurring n xs w p e,?_⟩
  rw [actual]
  exact ⟨(forever n xs w p e).2.1,fun f => e ((spatial n xs w p).mp f)⟩

theorem works :
    let x := (code xs.length).row (input xs w)
    let q := clock n xs w
    x=q.x ∧ q.Loaded program ∧ q.P=2^28 ∧
    q.tap (tapIndex n xs)+↑(contact n xs)=point n xs.length ∧
    ((∃i,lost x i) ↔ Reaches (CTS.initial program (input xs w))) ∧
    ((∃i,lost x i) ↔ ∃i,q.RawReport (shape program) 3 i 0) ∧
    ((∃i,lost x i) ↔ q.Mark program.size 3 (q.row (epoch n xs))) ∧
    (∀t,breaks x t ↔ t=stamp n xs ∧ w=intact n) := by
  have a := installed n xs w p
  have e := a.trans (actual n xs w).symm
  refine ⟨e,loaded ..,rate ..,location n xs w,?_,?_,?_,?_⟩
  · rw [a,loss n xs w p,source n xs p]
  · rw [a,loss n xs w p,←spatial n xs w p,←actual n xs w]
    exact observer n xs w p
  · rw [a,loss n xs w p]
    exact (parsed n xs w p).symm
  rw [a]
  exact exactBreak n xs w p

end Rule30.SparseTag.Square.Bars
