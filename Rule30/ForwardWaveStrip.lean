import Rule30.ForwardWaveClock

/-!
A word match at the source releases one westward message. Its one-bit
enable is preserved on each 01 pair and consumed at the first mismatch.
The physical test that consumes the message can take place at either site.
-/
namespace Rule30.ForwardWave
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (panel code launch)
open CTS (Program)
open Pulse (Word)
open ForwardBounce (AtLevel)

/-- Each distance uses one raw site of the unmodified spacetime. A true test
is a departure from the right-to-left alternation 1,0,1,0,... -/
def strip (x : Row) (b i : Nat) := HeadContact.probe (frame x b) (-2) i

/-- All westbound messages use these sites, including an unconditionally
transmitted payload, if present. The coordinates are for verification. -/
def tick (b i : Nat) := b+i/2
def site (b i : Nat) : Int := -2-↑i+↑(tick b i)

theorem original (x : Row) (b i : Nat) :
    strip x b i=(if i%2=0 then !(run x (tick b i) (site b i))
      else run x (tick b i) (site b i)) := by
  rw [strip,HeadContact.probe,←Ruler.add]
  rfl

theorem adjacent (b i : Nat) :
    (tick b (i+1)=tick b i ∧ site b (i+1)=site b i-1) ∨
    (tick b (i+1)=tick b i+1 ∧ site b (i+1)=site b i) := by
  unfold tick site
  unfold tick
  omega

theorem west (b i : Nat) : tick b (i+2)=tick b i+1 ∧ site b (i+2)=site b i-1 := by
  unfold tick site
  unfold tick
  omega

def openTo (tests : Nat → Bool) (a i : Nat) :=
  ∀ k, a≤k → k<i → tests k=false

def breakAt (tests : Nat → Bool) (a i : Nat) :=
  openTo tests a i ∧ tests i=true

variable {tests : Nat → Bool} {a i j k : Nat}

theorem enter : openTo tests a a := by intro k y z;omega

theorem localStep (h : a≤i) :
    openTo tests a (i+1) ↔ openTo tests a i ∧ tests i=false := by
  constructor
  · intro u
    exact ⟨fun k d e => u k d (by omega),u i h (by omega)⟩
  rintro ⟨u,v⟩ k d e
  by_cases w : k=i
  · rw [w,v]
  exact u k d (by omega)

theorem breakAt.bound (h : breakAt tests a i) (u : a≤i) :
    openTo tests a j ↔ j≤i := by
  constructor
  · intro t
    by_cases w : j≤i
    · exact w
    have := t i u (by omega)
    rw [h.2] at this;contradiction
  intro v k d e
  exact h.1 k d (by omega)

theorem breakAt.only (h : breakAt tests a i) (u : a≤i) (v : a≤j) :
    breakAt tests a j ↔ j=i := by
  constructor
  · intro y
    have l := (h.bound u).mp y.1
    have d := (y.bound v).mp h.1
    omega
  rintro rfl
  exact h

/-- A diagnostic replacement of any one passage cell with the opposite
reading disables the message at its originally observed destination.
This permits arbitrary changes after the replaced reading. -/
theorem breakAt.necessary (h : breakAt tests a i) (e : a≤k) (v : k<i)
    (other : Nat → Bool) (flip : other k≠tests k) : ¬ openTo other a i := by
  intro u
  exact flip ((u k e v).trans (h.1 k e v).symm)

def station (p : Program) (j : Nat) := (panel p).distance j

def flags (p : Program) (w : Word) (s : Nat) := strip ((code p).row w) (period p*s)

theorem deeper (p : Program) (e : j<k) : station p j<station p k := by
  have v := (panel p).decreasing e
  have u := (panel p).geometry j
  have l := (panel p).geometry k
  unfold station
  omega

theorem reaches (p : Program) (j : Nat) : first p≤station p j := by
  cases j with
  | zero => exact Nat.le_refl _
  | succ k => exact Nat.le_of_lt (deeper p (Nat.succ_pos _))

theorem emitted (p : Program) (w : Word) (s : Nat) :
    frame ((code p).row w) (period p*s)=(panel p).stream (launch 0 w+s) := by
  rw [Queue.encoded,←timed]
  exact (panel p).clock _ s

variable {w : Word} {p : Program} {s : Nat}

theorem collision (e : AtLevel (launch 0 w+s) j) :
    breakAt (flags p w s) (first p) (station p j) := by
  have u := ForwardEdge.face_at (p:=p) (O:=launch 0 w) (t:=s) rfl e
  have d := (panel p).geometry j
  have q : (panel p).source= -2 := rfl
  have a := ForwardDuet.gap u.aligned
  have v : ForwardDuet.distance (ForwardEdge.index p (ForwardEdge.face p (launch 0 w) s j) j)
      =station p j := by
    simp only [ForwardDuet.distance,ForwardEdge.index,station]
    omega
  rw [v] at a
  change HeadContact.Stops ((panel p).stream (launch 0 w+s)) (-2) (station p j) at a
  unfold breakAt openTo flags strip
  rw [emitted]
  have z : 0<first p := ((panel p).geometry 0).1
  exact ⟨fun i l h => a.1 i (by omega) h,a.2⟩

theorem level (w : Word) (s : Nat) : ∃ j, AtLevel (launch 0 w+s) j := by
  have u : 0<launch 0 w+s := by simp [launch];omega
  obtain ⟨j,m,e⟩ := Ruler.decompose _ u
  exact ⟨j,m,e⟩

theorem only (e : AtLevel (launch 0 w+s) j) (p : Program) (u : first p≤i) :
    breakAt (flags p w s) (first p) i ↔ i=station p j :=
  (collision e).only (reaches p j) u

end Rule30.ForwardWave
