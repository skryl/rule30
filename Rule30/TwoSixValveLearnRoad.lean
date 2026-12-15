import Rule30.TwoSixValveLearnClock

/-!
Eight probes, assigned by tap index modulo eight. As the
active range moves west, shared addresses retain their probes.
In particular both timing sites remain under continuous
observation from acceptance to the following acceptance.
-/
namespace Rule30.Two.Six.Valve.Learn
open Ray.Field (Board Calibrated)
open Track (Line Path Parked Port Found release)
open Arithmetic (Tape)

abbrev Lane := Fin 8
abbrev Crew := Lane → Path

def lane (j : Nat) : Lane := ⟨j%8,by omega⟩

def index (d : Nat) (q : Lane) :=
  if q.val<d then q.val+8*((d-1-q.val)/8) else 0

def point (s : Board) (d : Nat) (q : Lane) :=
  if d=0 then 14 else s.tap (index d q)

def Park (s : Board) (p : Crew) (d t : Nat) :=
  ∀ q, Parked (p q) (point s d q) t

def sample (s : Board) (p : Crew) (j t : Nat) := Pipe.live s (p (lane j) t) t

def Active (s : Board) (p : Crew) (u : Port) (z : Line) (n lag t : Nat) :=
  ∀ j, u.width≤j+2 → j<u.width+n → ∀ k,
    (if j<u.width then u.now else Track.launch u z lag)≤k → k≤t → p (lane j) k=s.tap j

variable {s : Board} {p : Crew} {z : Line} {u : Port} {d e j n lag t : Nat}

theorem inside (l : 0<d) (q : Lane) : index d q<d := by
  unfold index
  split <;> omega

theorem monotone (l : d≤e) (q : Lane) : index d q≤index e q := by
  unfold index
  split <;> split <;> omega

theorem assigned (l : j<d) (g : d≤j+8) : index d (lane j)=j := by
  simp only [index,lane]
  split <;> omega

theorem site (s : Board) (l : j<d) (g : d≤j+8) :
    point s d (lane j)=s.tap j := by
  rw [point,if_neg (by omega),assigned l g]

theorem high (h : Calibrated s) (d : Nat) (q : Lane) : point s d q≤14 := by
  rw [point]
  split
  · exact Int.le_refl _
  exact Track.bound h _

theorem advance (h : Calibrated s) (l : d≤e) (q : Lane) :
    point s e q≤point s d q := by
  by_cases r : d=0
  · rw [show point s d q=14 from if_pos r]
    exact high h _ _
  rw [point,point,if_neg (by omega),if_neg r]
  exact Track.west h (monotone l q)

theorem relocate (h : Calibrated s) (f : Found s (u.width+n) z) (x : Park s p d u.now)
    (l : u.width≤d) (b : d≤u.width+n) (a : 0<n) (y : n≤6) (g : Track.launch u z lag≤t) :
    ∃ q, (∀ j k, k≤u.now → q j k=p j k) ∧ Active s q u z n lag t ∧ Park s q (u.width+n) t := by
  let q := fun j => Track.shift (p j) (point s (u.width+n) j) (release u z lag)
  have r (j : Lane) : Track.Extends (p j) (q j) u z lag (point s (u.width+n) j) := by
    have v := advance h b j
    unfold q
    rw [point,if_neg (by omega)]
    rw [point,if_neg (by omega)] at v
    exact Track.travel h f (inside (by omega) j) (x j) v (high h _ _) lag
  refine ⟨q,fun j k m => (r j).1 k (by unfold release;omega),?_,
    fun j => (r j).2.later (by omega)⟩
  intro j a m k o _
  have v := site s m (by omega)
  by_cases h' : j<u.width
  · rw [if_pos h'] at o
    have e := site s (show j<d by omega) (by omega)
    have now : u.now≤release u z lag := by unfold release;omega
    unfold q Track.shift
    split
    · exact ((x _).2 k o).trans e
    rw [(x _).2 _ now,e,v,Track.drive]
    omega
  rw [if_neg h'] at o
  exact ((r _).2.2 k (by omega)).trans v

end Rule30.Two.Six.Valve.Learn
