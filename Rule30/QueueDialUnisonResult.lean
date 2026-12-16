import Rule30.QueueDialUnisonReport

/-! Same absolute late launch, same physical aperture, same entire
receiver half-line. The rightmost cell in the comparison below
is the first difference coming from the east. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Unison
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
open Collision (machine input now late price strobe tail q Wire sample)
set_option maxRecDepth 4096

variable (two : Bool) (n : Nat) (b : Bool) (u : Nat)
def plan := if two then both n b else straight n b
def date := if two then together n else laterAt n
def reference := blank (date two n) u
def seed := (plan two n b).seed n b u
def swap := (plan two n b).swap n b u
def cable := (plan two n b).cable n b u

theorem schedule : (plan two n b).launch n b=date two n := by
  cases two
  · exact (togetherLate n b).2
  exact (togetherBoth n b).2

theorem commonTemplate : (plan two n b).template n b u=reference two n u := by
  rw [Rate.template,schedule];rfl

theorem equal : Matched (cable two n b u) (reference two n u) := by
  refine ⟨schedule ..,?_,rfl⟩
  exact congrArg (·+1) (schedule two n b)

theorem pair : Matched (cable two n b u) (cable two n (!b) u) := by
  obtain ⟨e,f,g⟩ := equal two n b u
  obtain ⟨x,y,z⟩ := equal two n (!b) u
  exact ⟨e.trans x.symm,f.trans y.symm,g.trans z.symm⟩

def flight (t : Nat) (i : Int) := run (seed two n b u) (date two n+t) i
def site (t : Nat) := (reference two n u).tip-↑t

theorem raw (t : Nat) (l : t≤(reference two n u).span) :
    flight two n b u t (site two n u t)=
      if t<(reference two n u).span then b else !b := by
  let s := cable two n b u
  have m := equal two n b u
  have h : date two n=s.time := (schedule two n b).symm
  have g : seed two n b u=s.seed b := Rate.assembled ..
  rw [flight,g,h,site,←m.joint.1,←m.flight]
  split
  · exact s.path _ _ ‹_›
  rename_i k
  have e : t=s.span := by have := m.flight;unfold s;omega
  rw [e,show s.tip-↑s.span=s.hub+31 by unfold Wire.tip;omega]
  exact s.arrives b

theorem sameWest (t : Nat) (i : Int) (l : i<site two n u t) :
    flight two n b u t i=flight two n (!b) u t i := by
  have h := pair two n b u
  have g := (equal two n b u).joint.1
  have a := h.approach b (!b) t i (by unfold site at l;omega)
  have e : (cable two n b u).time=date two n := schedule ..
  have f : (cable two n (!b) u).time=date two n := schedule ..
  rw [e,f] at a
  rw [flight,flight,seed,seed,Rate.assembled,Rate.assembled]
  exact a

theorem exchange (t : Nat) (i : Int) (l : i≤site two n u t) :
    swap two n b u (date two n+t) i=flight two n (!b) u t i := by
  have e := pair two n b u
  have u₀ : (cable two n b u).time=date two n := schedule ..
  have u₁ : (cable two n (!b) u).time=date two n := schedule ..
  have k : (cable two n b u).tip=(reference two n u).tip := (equal two n b u).joint.1
  rw [swap,Rate.trial,flight,seed,Rate.assembled]
  change (cable two n b u).trial b _ _=run ((cable two n (!b) u).seed (!b)) _ i
  rw [Wire.exchange _ _ _ (by omega)]
  -- The rows through the aperture differ only at the genuine head.
  rw [run_add,run_add]
  apply light_cone
  intro j _ hi
  rw [←u₀]
  by_cases f : j=(cable two n b u).tip
  · have x := (cable two n b u).path (!b) 0 (cable two n b u).pos
    have y := (cable two n (!b) u).path (!b) 0 (cable two n (!b) u).pos
    simp only [Nat.add_zero,Int.natCast_zero,Int.sub_zero] at x y
    rw [f,x,e.same,e.joint.1,y]
  conv => rhs;rw [e.same]
  exact e.sameWest (!b) (!b) _ (by unfold site at l;omega)

theorem opposite (t : Nat) (l : t≤(reference two n u).span) :
    flight two n b u t (site two n u t)≠flight two n (!b) u t (site two n u t) := by
  rw [raw two n b u t l,raw two n (!b) u t l]
  split <;> cases b <;> decide

theorem verdict :
    let x := seed two n b u
    let has := ∃i,Copper.Flag.carries (now b i).tape
    (Watched.alarm.eventually x ↔ has) ∧ (Failed (run x) 0 ↔ has) ∧
    ((∃t,hit (swap two n b u t) 0) ↔ ¬has) :=
  (plan two n b).correct n b u

theorem stationary :
    let s := reference two n u
    First (seed two n true u) 0 s.report ∧
    Broken (run (seed two n true u)) 0 (s.report+1) ∧
    (∀t,¬hit (run (seed two n false u) t) 0) ∧
    (∀t,¬hit (swap two n true u t) 0) ∧ hit (swap two n false u s.report) 0 := by
  have f := (equal two n true u).joint.2.2
  have g := (equal two n false u).joint.2.2
  dsimp only
  rw [seed,seed,Rate.assembled,Rate.assembled,swap,swap,Rate.trial,Rate.trial]
  have h := (cable two n true u).active
  have k := (cable two n false u).gained.1
  rw [f] at h
  rw [g] at k
  exact ⟨h.1,h.2,(cable two n false u).quiet,(cable two n true u).lost,k⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Unison
