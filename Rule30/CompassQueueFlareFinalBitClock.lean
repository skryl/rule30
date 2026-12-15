import Rule30.CompassQueueFlareFinalBitCode

/-!
A fixed six-phase clock, independent of the input size and of the
operand. The local observer itself only looks for 00 at site two.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FinalBit
open Column
open Cut.Double (testAt)
open Bell.Crest.Scan.Relay (Form Before)
set_option Elab.async false

def delay (j : Nat) := [24,39,584,590,592,595][j]!
def stamp (j : Nat) := 572*(j/6)+delay (j%6)
def pulse (k : Nat) := testAt k+15

variable {d k i j : Nat} {b : Bool}

theorem increasing (h : i<j) : stamp i<stamp j := by
  have a : ∀ x y : Fin 6, x.val<y.val → delay x.val<delay y.val := by decide
  have e : ∀ x : Fin 6, 24≤delay x.val ∧ delay x.val≤595 := by decide
  let x : Fin 6 := ⟨i%6,by omega⟩
  let y : Fin 6 := ⟨j%6,by omega⟩
  change 572*(i/6)+delay x.val<572*(j/6)+delay y.val
  by_cases u : i/6=j/6
  · have := a x y (by dsimp [x,y];omega)
    omega
  have := (e x).2
  have := (e y).1
  omega

theorem schedule (k j : Nat) (l : j<6) :
    stamp (6*k+j)=572*k+delay j := by
  rw [stamp,show (6*k+j)/6=k by omega,show (6*k+j)%6=j by omega]

theorem tick (k : Nat) : stamp (6*k)=testAt k := by
  rw [←Nat.add_zero (6*k),schedule _ _ (by decide),testAt,Nat.add_comm]
  rfl

theorem sync (k : Nat) : stamp (6*k+1)=pulse k := by
  rw [schedule _ _ (by decide),show delay 1=39 by decide];unfold pulse testAt;omega

theorem armed (d : Nat) (b : Bool) : Armed (board d b) (site 0) := by
  rw [row];exact Cut.Double.armed _

theorem form (d : Nat) (b : Bool) : Form (panel (slots d) b) := ⟨_,_,_,rfl⟩

theorem positive (d : Nat) :
    (∀ j<rounds d,Cut.Double.Miss (panel (slots d) false) j) ∧
    Cut.Double.Hit (panel (slots d) false) (rounds d) := by
  rw [selectedPanel,←slotsAt]
  exact Cut.Double.choice _ _ (by omega)

theorem negative (d : Nat) :
    ¬rings (board d true) ∧ ∀ k,Cut.Double.Miss (panel (slots d) true) k := by
  rw [row,neutralPanel]
  exact (Cut.Double.ongoing _).2.2

theorem before (d : Nat) (b : Bool) (k : Nat) (h : b=false → k≤rounds d) :
    Before (panel (slots d) b) (3*k+1) := by
  cases b
  · exact fun _ l => ((positive d).2.1.1 _ (by have := h rfl;omega)).2
  rw [neutralPanel]
  exact fun j _ => ((Cut.Double.ongoing _).1 j).2

theorem firstAlarm (d : Nat) : first (board d false) (stamp (finish d)+1) := by
  rw [row,finish,sync,show pulse (rounds d)+1=Cut.Double.deadline (rounds d) by
    unfold Cut.Double.deadline pulse testAt;omega]
  exact (positive d).2.2.2.2.2.1

theorem missed (d : Nat) : Heartbeat.breaks (board d false) (stamp (finish d)) :=
  Heartbeat.missing (armed ..) (firstAlarm d)

theorem intact (d t : Nat) : run (board d true) t 2=Heartbeat.high 0 t :=
  Heartbeat.forever (armed ..) (negative d).1 t

theorem heads (d : Nat) (b : Bool) (k : Nat) (h : b=false → k≤rounds d) :
    (trial (input d b) k).tape.head?=some (run (board d b) (testAt k) 10) := by
  rw [row]
  cases b with
  | true =>
    rw [((negative d).2 k).2.1]
    rcases Nat.lt_or_ge k (rounds d) with u|u
    · exact (reach d true).2 _ u
    rw [live u];rfl
  | false =>
    rcases Nat.eq_or_lt_of_le (h rfl) with rfl|u
    · rw [(positive d).2.2.2.1,(reach d false).1];rfl
    rw [((positive d).1 _ u).2.1]
    exact (reach d false).2 _ u

theorem singleton (d : Nat) (b : Bool) :
    let w := input d b
    let k := rounds d
    (writes w (6*k)).drop (6*k-w.length)=[run (board d b) (testAt k) 10] ∧
    (trial w k).tape=[run (board d b) (testAt k) 10] ∧
    run (board d b) (testAt k) 10=b := by
  have p := heads d b (rounds d) (fun _ => Nat.le_refl _)
  rw [(reach d b).1] at p
  have a : run (board d b) (testAt (rounds d)) 10=b := (Option.some.inj p).symm
  dsimp only
  rw [a,(reach d b).1]
  exact ⟨(generated d b).2.2,rfl,rfl⟩

theorem byStep (d : Nat) (b : Bool) (j : Nat) :
    CTS.halted (state (input d b) j) ↔ ∃ t≤stamp j, Heartbeat.lost (board d b) t := by
  rw [halted]
  constructor
  · rintro ⟨rfl,l⟩
    refine ⟨_,?_,(missed d).1⟩
    rcases Nat.eq_or_lt_of_le l with rfl|l
    · exact Nat.le_refl _
    exact Nat.le_of_lt (increasing l)
  rintro ⟨t,l,e⟩
  cases b
  · refine ⟨rfl,Nat.le_of_not_gt ?_⟩
    intro u
    exact Heartbeat.incompatible e ((missed d).2 _ e.1 (Nat.lt_of_le_of_lt l (increasing u)))
  exact False.elim ((negative d).1 ((Heartbeat.event (armed ..)).mp ⟨_,e⟩))

theorem timed (d : Nat) (b : Bool) (t : Nat) :
    Heartbeat.breaks (board d b) t ↔ ∃ j,Exhaust (input d b) j ∧ t=stamp j := by
  constructor
  · intro p
    cases b
    · have := ((Heartbeat.first_miss (armed ..)).mp p).unique (firstAlarm d)
      exact ⟨_,exhaust d,by omega⟩
    exact False.elim ((negative d).1 ((Heartbeat.event (armed ..)).mp ⟨_,p.1⟩))
  rintro ⟨j,h,rfl⟩
  obtain ⟨rfl,l⟩ := (halted ..).mp h.1
  have e : j=finish d := by
    by_cases u : finish d<j
    · exact False.elim (h.2 _ u (exhaust d).1)
    omega
  rw [e];exact missed d

theorem correct (d : Nat) (b : Bool) :
    let w := input d b
    let x := code.row w
    (Halts CTS.next CTS.halted (start w) ↔ ∃ t,Heartbeat.lost x t) ∧
    (Halts CTS.next CTS.halted (start w) ↔ detects x) ∧
    (∀ t,Heartbeat.breaks x t ↔ ∃ j,Exhaust w j ∧ t=stamp j) := by
  have a : Halts CTS.next CTS.halted (start (input d b)) ↔
      ∃ t,Heartbeat.lost (board d b) t := by
    rw [language]
    constructor
    · rintro rfl;exact ⟨_,(missed d).1⟩
    rintro ⟨t,h⟩
    cases b
    · rfl
    exact False.elim ((negative d).1 ((Heartbeat.event (armed ..)).mp ⟨_,h⟩))
  exact ⟨a,a.trans (Heartbeat.local_test (armed ..)),timed d b⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FinalBit
