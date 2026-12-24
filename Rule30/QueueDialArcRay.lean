import Rule30.QueueDialArcPeak

/-! A pulse at an old mark q is the test that the current first
difference is at or beyond q. It can be read in the same sweep
that compares the current depth with the record mark. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Arc
open Pulse (Word)
open Gong (release)
open Ruler (frame)
local notation "seed" => Anchor.seed
local notation "depth" => Anchor.depth
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def pulse (x : Row) (q t : Nat) :=
  ∃z,Glint.flash x t z=true ∧ q≤z

def train (x : Row) (q i : Nat) :=
  ∀t,0<t → (pulse x q t ↔ 2^i∣t)

theorem edge (w : Word) : train (seed w) 0 0 := by
  intro t l
  obtain ⟨i,k,g⟩ := Ruler.decompose t l
  exact ⟨fun _ => Nat.one_dvd _,fun _ =>
    ⟨_,(Glint.detects w _ i k g _).mpr rfl,Nat.zero_le _⟩⟩

theorem marked (w : Word) (i : Nat) : train (seed w) (depth w i) i := by
  intro t l
  obtain ⟨j,k,g⟩ := Ruler.decompose t l
  constructor
  · rintro ⟨z,h,y⟩
    rw [(Glint.detects w _ j k g _).mp h] at y
    have f : i≤j := Nat.le_of_not_gt (fun a => Nat.not_le.mpr (Anchor.ordered w a) y)
    rw [g];exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 f) _
  intro h
  have a : i≤j := by
    apply Nat.le_of_not_gt
    intro e
    obtain ⟨r,u⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 e) h
    rw [g,Nat.pow_succ,Nat.mul_assoc] at u
    have := Nat.mul_left_cancel (Nat.two_pow_pos _) u;omega
  refine ⟨_,(Glint.detects w _ j k g _).mpr rfl,?_⟩
  rcases Nat.eq_or_lt_of_le a with e|e
  · subst j;exact Nat.le_refl _
  exact Nat.le_of_lt (Anchor.ordered w e)

def next (x : Row) (q s t : Nat) :=
  s<t ∧ pulse x q t ∧ ∀u,s<u → u<t → ¬pulse x q u

def wait (x : Row) (q : Nat) : Nat → Nat → Nat → Prop
  | 0,s,t => t=s
  | k+1,s,t => ∃u,next x q s u ∧ wait x q k u t

variable {x : Row} {q i : Nat}

theorem period (h : train x q i) (s t : Nat) (l : 2^i∣s) :
    next x q s t ↔ t=s+2^i := by
  have p := Nat.two_pow_pos i
  have e : next x q s (s+2^i) := by
    refine ⟨by omega,(h _ (by omega)).mpr (Nat.dvd_add l (Nat.dvd_refl _)),?_⟩
    intro u f y g
    obtain ⟨m,a⟩ := l
    obtain ⟨n,b⟩ := (h _ (by omega)).mp g
    have c := Nat.lt_of_mul_lt_mul_left (by omega : 2^i*m<2^i*n)
    have d := Nat.mul_le_mul_left (2^i) (show m+1≤n by omega)
    rw [Nat.mul_succ] at d;omega
  constructor
  · intro g
    exact Nat.le_antisymm
      (Nat.le_of_not_gt fun a => g.2.2 _ e.1 a e.2.1)
      (Nat.le_of_not_gt fun a => e.2.2 _ g.1 a g.2.1)
  rintro rfl;exact e

theorem counts (h : train x q i) (k s t : Nat) (l : 2^i∣s) :
    wait x q k s t ↔ t=s+2^i*k := by
  induction k generalizing s with
  | zero => simp [wait]
  | succ k ih =>
    rw [wait,Nat.mul_succ]
    have a := ih (s+2^i) (Nat.dvd_add l (Nat.dvd_refl _))
    constructor
    · rintro ⟨u,e,g⟩
      rw [(period h _ _ l).mp e,a] at g;omega
    exact fun g => ⟨_,(period h _ _ l).mpr rfl,a.mpr (by omega)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Arc
