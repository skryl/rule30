import Rule30.CompassBellApertureSevenSoundCurrent
import Rule30.WatchHeadCanalTideResult

/-! Actual Queue commands, occupied launches, and the marked parse.
Both the source and the stationary detector use this new row. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Current
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry
open Flare
open SparseTag
open Focus.Path (state elapsed)
open Fast (shape)

abbrev prog := SparseTag.program
def Live (xs : Bits) (n : Nat) (b : Bool) (i : Nat) := b=true → i≤Tide.index xs.length n
def tape (xs : Bits) (n : Nat) (b : Bool) (i : Nat) := Focus.Path.state prog (Tide.raw xs n b) i

variable (xs : Bits) (n : Nat) (b : Bool)

theorem reports (i : Nat) :
    (clock xs n b).RawReport (shape prog) 3 i 0 ↔ Mark (tape xs n b i) :=
  ((clock xs n b).rawMarkedStep (p:=SparseTag.target) (loaded xs n b)
    ((clock xs n b).start (p:=prog) (w:=Tide.raw xs n b) rfl) i).symm

theorem observed :
    let q := clock xs n b
    alarmBit.eventually q.x ↔ ∃ i,q.RawReport (shape prog) 3 i 0 := by
  have g := (verdict xs n b).1
  rw [encoded] at g
  exact g.trans ((clock xs n b).rawObserver (p:=SparseTag.target)
    (w:=Tide.raw xs n b) (loaded xs n b) rfl)

theorem live {i : Nat} (h : Live xs n b i) :
    Couple.Path SparseTag.target (Tide.raw xs n b) i := by
  intro j l
  cases b
  · exact Tide.sustained xs n _
  have u := h rfl
  exact Tide.path xs n j (by omega)

theorem advancing {i : Nat} (h : Live xs n b i) :
    let q := clock xs n b
    let x := tape xs n b i
    let u := elapsed prog (Tide.raw xs n b) i
    q.State x u ∧ q.parse (q.row u) (3*i) x.tape=true ∧
    ∃ t,0<t ∧ (∀ d,q.RawMove (shape prog) (q.row u) d ↔ d=t) ∧
      u+t=elapsed prog (Tide.raw xs n b) (i+1) ∧ q.State (CTS.next x) (u+t) :=
  Focus.Path.move (loaded xs n b) (w:=Tide.raw xs n b) rfl (by
    intro j l
    have e := live xs n b h
    exact Tide.steady xs n b j (fun k x => e k (by omega)))

theorem positiveRank : (clock xs n true).E+Tide.age xs n=
    Rotor.Front.Pair.Compass.Queue.launch (Tide.address xs.length n) (Ratio.payload n) := Tide.arrival xs n

theorem earlier :
    let q := clock xs n true
    let k := Tide.index xs.length n
    let u := Tide.age xs n
    q.RawReport (shape prog) 3 k 0 ∧ (∀ i<k,¬q.RawReport (shape prog) 3 i 0) ∧
    Canal.Age.Run prog q 0 k u ∧ q.Mark prog.size 3 (q.row u) := by
  have r := (reports xs n true _).mpr (Tide.marked xs n)
  refine ⟨r,fun j h e => (Tide.path xs n j h).2 ((reports xs n true j).mp e),?_⟩
  obtain ⟨u,g,z⟩ := Canal.Age.raw (loaded xs n true) r
  have a := g.edge (w:=Tide.raw xs n true) rfl
  change Tide.entry xs n true+u=Rotor.Front.Pair.Compass.Queue.launch (Tide.address xs.length n)
    (Focus.Path.state prog (Tide.raw xs n true) (Tide.index xs.length n)).tape at a
  rw [Tide.generated] at a
  have h : u=Tide.age xs n := Nat.add_left_cancel (a.trans (Tide.arrival xs n).symm)
  rw [←h]
  exact ⟨g,z⟩

theorem vacant (j : Nat) (c : Bool) (w : Bits) :
    let q := clock xs n false
    q.parse (q.row (Tide.age xs n)) j (c::w)=false :=
  Strike.Bad.excludes (c:=clock xs n false) (n:=Tide.age xs n) (Tide.noTape xs n) j c w

theorem marked :
    let q := clock xs n b
    q.Mark prog.size 3 (q.row (Tide.age xs n)) ↔ b=true := by
  cases b
  · constructor
    · rintro ⟨j,v,_,g⟩
      exact False.elim (Bool.false_ne_true ((vacant xs n j true v).symm.trans g))
    intro h;cases h
  exact iff_of_true (earlier xs n).2.2.2 rfl

theorem occupied :
    let c := clock xs n b
    let t := Tide.time xs n
    (run c.x t (port xs n)=true ↔ c.Mark prog.size 3 (c.row (Tide.age xs n))) ∧
    (Failed c.x ↔ c.Mark prog.size 3 (c.row (Tide.age xs n))) := by
  have e := marked xs n b
  have z := Shell.verdict (entered xs n b)
  dsimp only at e ⊢
  rw [e]
  refine ⟨?_,z.2⟩
  change run (physical xs n b) _ _=_ ↔ _
  rw [(signal xs n b).2]

end Rule30.Watched.Control.Seven.Edge.Sound.Current
