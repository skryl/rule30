import Rule30.WatchHeadCanalEastPath

/-! A finite source search suffices whenever each positive instance
has some marked tap in causal range of a fixed receiver by a third
of the elapsed time plus an input-dependent allowance. The search
needs no clock, tap positions, or simulated trajectory. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.East
open Fast (Clock)
open Compass.Pulse (Word)

def radius (e : Encoding) (w : Word) (r : Int) (d : Nat) :=
  (r+↑e.left.bits.length+↑d-e.start w).toNat

def cutoff (e : Encoding) (w : Word) (r : Int) (d : Nat) :=
  (2*radius e w r d+launch 0 w).log2/3

def test (p : Plan.Target) (w : Word) (k : Nat) :=
  let y := iterateSource CTS.next (CTS.initial p.prog w) k
  y.phase==p.mark && y.tape.head?==some true

def search (e : Encoding) (w : Word) (r : Int) (d : Nat) (p : Plan.Target) :=
  (List.range (cutoff e w r d+1)).any (test p w)

def near (e : Encoding) (w : Word) (r : Int) (d : Nat) (p : Plan.Target) :=
  ∃ (c : Clock) (k u : Nat), c.x=e.row w ∧ c.E=launch 0 w ∧ Age.Run p.prog c 0 k u ∧
    c.Mark p.prog.size p.mark.val (c.row u) ∧
    position c (3*k) u≤r+↑d+↑(c.P*u/3:Nat)

variable {e : Encoding} {c : Clock} {w : Word} {p : Plan.Target} {k u d : Nat} {r : Int}

theorem exactTest (p : Plan.Target) (w : Word) (k : Nat) :
    test p w k=true ↔ p.marked (iterateSource CTS.next (CTS.initial p.prog w) k) := by
  simp [test,Plan.Target.marked]

theorem exactSearch : search e w r d p=true ↔
    ∃ i≤cutoff e w r d, p.marked (iterateSource CTS.next (CTS.initial p.prog w) i) := by
  simp [search,exactTest,Nat.lt_succ_iff]

theorem threshold (a : c.x=e.row w) (f : c.E=launch 0 w)
    (g : Age.Run p.prog c 0 k u) (m : c.Mark p.prog.size p.mark.val (c.row u))
    (l : position c (3*k) u≤r+↑d+↑(c.P*u/3:Nat)) : k≤cutoff e w r d := by
  have s := (c.mark (p:=p) (g.endState (c.start f))).mpr m
  have b : (Age.current p.prog w k).head?=some true := s.2
  have z := launchAt g f
  have q := (clock e a).one z b
  have h : 7≤body (Age.current p.prog w k)+1 := by
    cases v : Age.current p.prog w k with
    | nil => rw [v] at b;contradiction
    | cons x v' => rw [v] at b;rw [body,show x=true from Option.some.inj b];simp
  have y := Nat.mul_le_mul_left (c.P*2^(3*k)) h
  rw [Nat.mul_assoc _ _ (body _+1),←formula,←z,Nat.mul_add] at y
  have o := Nat.le_mul_of_pos_left (radius e w r d) c.positive
  have x : c.P*2^(3*k)≤c.P*(2*radius e w r d+c.E) := by
    rw [Nat.mul_add,show c.P*(2*radius e w r d)=2*(c.P*radius e w r d) by
      rw [←Nat.mul_assoc,Nat.mul_comm c.P, Nat.mul_assoc]]
    unfold radius at *
    omega
  have n := Nat.le_of_mul_le_mul_left x c.positive
  rw [f] at n
  have z' := Nat.two_pow_pos (3*k)
  have := (Nat.le_log2 (by omega : 2*radius e w r d+launch 0 w≠0)).mpr n
  unfold cutoff
  omega

theorem distant (a : c.x=e.row w) (f : c.E=launch 0 w)
    (g : Age.Run p.prog c 0 k u) (m : c.Mark p.prog.size p.mark.val (c.row u))
    (l : cutoff e w r d<k) :
    ¬Responds (run c.x (c.P*u)) (position c (3*k) u) r (d+c.P*u/3) := by
  intro h
  have := h.reach
  exact Nat.not_le_of_lt l (threshold (p:=p) a f g m (by omega))

theorem reduction
    (h : Halts CTS.next p.marked (CTS.initial p.prog w) → near e w r d p) :
    Halts CTS.next p.marked (CTS.initial p.prog w) ↔ search e w r d p=true := by
  rw [exactSearch]
  constructor
  · intro g
    obtain ⟨x,i,t,a,b,z,m,l⟩ := h g
    exact ⟨i,threshold (p:=p) a b z m l,(x.mark (p:=p) (z.endState (x.start b))).mpr m⟩
  rintro ⟨i,_,a⟩
  exact ⟨i,a⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.East
