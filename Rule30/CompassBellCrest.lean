import Rule30.CompassBellCrestClock

/-!
A complete finite-patch installation with an external chronological
receiver. It retrieves the table and input from the row. It uses
growing addresses and one saved vector of raw bits, with no source
execution as an input. This is not a fixed local halt pattern.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
open Pulse (Word)
open Plan (Target)
open Port.Signal (steps)

def listen (capacity : Nat) (x : Row) : Reader :=
  let u := Port.query capacity x
  let d := Port.tag u.1 u.2
  ⟨scale d,d,u.1,u.2,x⟩

variable (p : Target) (w : Word)

theorem recovered :
    listen (bound p w) ((install p).row w)=reader (B p w) (Port.tag p w) p w := by
  rw [installed,listen,calibration]
  rfl

def encode : Encoding where
  left := Watched.code.right
  right := HeadPilot.background
  start u := (install (compiled p)).start (Drain.seed p u)
  data u := (install (compiled p)).data (Drain.seed p u)

def capacity := bound (compiled p) (Drain.seed p w)

def receiver := listen (capacity p w) ((encode p).row w)

theorem setup :
    receiver p w=reader (B (compiled p) (Drain.seed p w))
      (Port.tag (compiled p) (Drain.seed p w)) (compiled p) (Drain.seed p w) :=
  recovered _ _

theorem source (j : Nat) :
    let q := compiled p
    let v := Drain.seed p w
    let t := tick (B q v) q v j
    (receiver p w).scan t=some (j,j+(Drain.trace p w j).tape.length) ∧
    readout (B q v) (capacity p w+2*t) (Ruler.frame ((encode p).row w) t)=
      ⟨q,v,j,(Drain.trace p w j).tape⟩ := by
  dsimp only
  rw [setup]
  refine ⟨?_,invariant _ _ (nonempty p w) j⟩
  rw [rawTape]
  exact (ready _ _ (nonempty p w)).opening _ _

theorem silent (h : ¬Halts CTS.next p.marked (CTS.initial p.prog w)) (u : Nat) :
    (receiver p w).sounds u=false := by
  rw [setup,Reader.sounds]
  have s := ready (compiled p) (Drain.seed p w) (nonempty p w)
  have miss (t : Nat) := s.noPulse (compiled p)
    (fun j e => h ((Drain.exhaustion p w).mpr ⟨j,(rawTape p w j).trans e⟩))
    (fun j e => h ((Drain.singleton p w).mpr ⟨j,(rawTape p w j).trans e.2⟩)) t
  simp only [miss,Bool.and_false]

theorem first (h : Halts CTS.next p.marked (CTS.initial p.prog w)) :
    let q := compiled p
    let v := Drain.seed p w
    let r := receiver p w
    ∃ j, Drain.Final p w j ∧
      let t := tick (B q v) q v j
      let u := time r.post t
      r.sounds u=true ∧ run ((encode p).row w) u (site r.data r.post t)=true ∧
      ∀ i<u, r.sounds i=false := by
  obtain ⟨j,_,f⟩ := Drain.terminal p w h
  let t := tick (B (compiled p) (Drain.seed p w)) (compiled p) (Drain.seed p w) j
  let r := receiver p w
  have a : r.flag t=true ∧ ∀ i<t, r.flag i=false := by
    unfold r t
    rw [setup]
    refine (ready _ _ (nonempty p w)).firstPulse _ _ ?_ ?_ (finalSlot p w j f)
    · intro i le
      rcases Nat.lt_or_eq_of_le le with l|rfl
      · rw [←rawTape]
        exact (f.earlier i l).1
      rw [(finalSlot p w _ f).2]
      simp
    intro i l e
    exact (f.earlier i l).2.1 ((rawTape p w i).trans e.2)
  have z := r.first a
  exact ⟨j,f,z.1,((r.observed t).mp a.1).2.2.2,z.2⟩

theorem exact_signal :
    Halts CTS.next p.marked (CTS.initial p.prog w) ↔
      ∃ u, (listen (capacity p w) ((encode p).row w)).sounds u=true := by
  constructor
  · intro h
    obtain ⟨j,_,a,_⟩ := first p w h
    exact ⟨_,a⟩
  rintro ⟨u,e⟩
  apply Classical.byContradiction
  intro h
  change (receiver p w).sounds u=true at e
  rw [silent p w h u] at e
  contradiction

theorem pair_signal :
    Halts CTS.next p.marked (CTS.initial p.prog w) ↔
      ∃ t, (listen (capacity p w) ((encode p).row w)).pair t := by
  rw [exact_signal]
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨t,_,a⟩ := (Reader.physical _ _).mp h
    exact ⟨t,a⟩
  rintro ⟨t,h⟩
  exact ⟨_,(Reader.physical _ _).mpr ⟨t,rfl,h⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
