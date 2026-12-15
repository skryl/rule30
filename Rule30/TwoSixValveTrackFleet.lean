import Rule30.TwoSixValveTrackTravel

/-!
Fourteen probes cover the active tap, six targets, two
three-tap operands and the alarm. The first operand also
serves as the next command. The scanner and arithmetic head
use separate probes. The tap numbers never decrease.
-/
namespace Rule30.Two.Six.Valve.Track.Fleet
open Ray.Field (Board Calibrated)
open Arithmetic (Tape)
open Mux.Walk (UnitSpeed)

abbrev Lane := Fin 14
abbrev Paths := Lane → Path

/-- Right-align the lock and targets in the first seven lanes.
Inactive operand lanes remain at the last discovered tap. -/
def index (depth base tag : Nat) (j : Lane) :=
  if j.val<7 then depth+j.val-7 else
    min (depth-1) (if j.val<13 then base+(j.val-7) else tag)

def point (s : Board) (depth base tag : Nat) (j : Lane) :=
  if depth=0 then 14 else s.tap (index depth base tag j)

def finish (u : Port) := u.now+max 3 u.ref.length

structure Job where
  depth : Nat
  base : Nat
  tag : Nat
  lo : Nat
  hi : Nat

def Serves (s : Board) (p : Paths) (x : Job) :=
  ∀ j t, x.lo≤t → t≤x.hi → p j t=point s x.depth x.base x.tag j

def Covers (s : Board) (p : Paths) (xs : List Job) :=
  ∀ x, x∈xs → Serves s p x

def Staged (s : Board) (p : Paths) (u : Port) (depth base tag : Nat) :=
  ∀ j, Parked (p j) (point s depth base tag j) u.now

inductive Journey (s : Board) : Port → Nat → Nat → Nat → List Job → Prop where
  | start (t : Nat) : Journey s ⟨0,[],t⟩ 0 0 0 []
  | more {u v : Port} {d b a c e n i lag : Nat} {xs : List Job} {z : Line} {goal : Tape} :
      Journey s u d b a xs → Found s (u.width+n) z →
      First (check s z u n goal) (launch u z lag) v.now →
      v=claim s z u i v.now → (0<n ∧ n≤6 ∧ i≤n) → d≤u.width+n → b≤c → a≤e →
      Journey s v (u.width+n) c e
        (⟨u.width+n,c,e,launch u z lag-u.ref.length,finish v⟩::xs)

variable {s : Board} {d b a c e n i lag : Nat} {u v : Port} {xs : List Job} {goal : Tape}

theorem inside (l : 0<d) (j : Lane) : index d b a j<d := by
  unfold index
  split <;> omega

theorem monotone (x : d≤n) (y : b≤c) (z : a≤e) (j : Lane) :
    index d b a j≤index n c e j := by
  unfold index
  split
  · omega
  split <;> omega

theorem east (h : Calibrated s) (j : Lane) : point s d b a j≤14 := by
  unfold point
  split
  · exact Int.le_refl _
  exact bound h _

theorem farther (h : Calibrated s) (x : d≤n) (y : b≤c) (z : a≤e) (j : Lane) :
    point s n c e j≤point s d b a j := by
  by_cases l : d=0
  · rw [show point s d b a j=14 from if_pos l]
    exact east h _
  rw [point,point,if_neg (by omega),if_neg l]
  exact west h (monotone x y z j)

theorem target {q : Nat} (l : n≤6) (g : q<n) :
    index (i+n) b a ⟨7-n+q,by omega⟩=i+q := by
  rw [index,if_pos (by simp;omega)]
  simp only;omega

theorem lock (l : n≤6) :
    index (i+n) b a ⟨6-n,by omega⟩=i-1 := by
  rw [index,if_pos (by simp;omega)]
  simp only;omega

theorem operand {q : Nat} (l : q<6) (g : b+q<d) :
    index d b a ⟨7+q,by omega⟩=b+q := by
  simp only [index]
  split
  · omega
  split <;> omega

theorem flag (g : a<d) : index d b a ⟨13,by decide⟩=a := by
  simp only [index,if_neg (show ¬13<7 by decide),if_neg (show ¬13<13 by decide)]
  omega

theorem Journey.advance (x : Journey s u d b a xs) (m : Move s u lag n goal i v)
    (r : 0<n ∧ n≤6 ∧ i≤n) (l : d≤u.width+n) (f : b≤c) (g : a≤e) :
    ∃ ys, Journey s v (u.width+n) c e ys := by
  obtain ⟨z,t,k,p,rfl⟩ := m
  exact ⟨_,.more (goal:=goal) (i:=i) x t p rfl r l f g⟩

theorem Journey.before (x : Journey s u d b a xs) (q : Job) (l : q∈xs) : q.hi≤finish u := by
  induction x with
  | start => cases l
  | @more u v _ _ _ _ _ _ _ lag _ z _ _ _ t _ _ _ _ _ ih =>
    rcases List.mem_cons.mp l with rfl|g
    · exact Nat.le_refl _
    have y := ih g
    have b := t.1
    unfold launch at b
    unfold finish at *
    omega

theorem Journey.realized (h : Calibrated s) (x : Journey s u d b a xs) :
    ∃ p, Covers s p xs ∧ Staged s p u d b a := by
  induction x with
  | start => exact ⟨fun _ _ => 14,fun _ g => (by cases g),fun _ => (parked 14).later (Nat.zero_le _)⟩
  | @more u v d b a c e n _ lag xs z _ m f t _ r l k w ih =>
    obtain ⟨p,g,q⟩ := ih
    let y := fun j => shift (p j) (point s (u.width+n) c e j) (release u z lag)
    have j (i : Lane) : Extends (p i) (y i) u z lag (point s (u.width+n) c e i) := by
      have v := farther h l k w i
      unfold y
      rw [point,if_neg (by omega)]
      rw [point,if_neg (by omega)] at v
      exact travel h f (inside (by omega) i) (q i) v (east h i) lag
    refine ⟨y,?_,fun i => (j i).2.later (Nat.le_trans (Nat.sub_le ..) t.1)⟩
    intro x hx i s l' b'
    rcases List.mem_cons.mp hx with rfl|hx
    · exact (j i).2.2 _ l'
    have b'' := m.before x hx
    rw [(j i).1 _ (by unfold release;unfold finish at b'';omega)]
    exact g _ hx _ _ l' b'

end Rule30.Two.Six.Valve.Track.Fleet
