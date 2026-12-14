import Rule30.ForwardDelayState
import Rule30.ForwardPaceScan

/-!
A single initial measurement of the *scale* of the left edge.
For a fixed program every input of the same length gives the same
scale. The moving sensor first reads the finite program, reaching
ray zero in time for the opening of the first command.
-/
namespace Rule30.ForwardDelay
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (panel code data stop limit)
open Pulse (Word)
open CTS (Program Config initial)
open ForwardSlice (Device device)
open ForwardPace (literal prep)

def setup (size d : Nat) (x : Row) :=
  ForwardSlice.load size d (prep d (literal x (↑d+1)))

def magnitude (x : Row) (B : Nat) := Span.leading (Span.width x B)

def arm (d : Device) (v : Nat) (x : Row) : Rig :=
  ⟨⟨0,d.P,v,d.P*d.P⟩,frame x (opening d.P)⟩

theorem range (p : Program) :
    ForwardPace.initial (data p).length≤opening (panel p).P := by
  let d := (data p).length
  have z : d+2 < 2*Tally.period d := HeadBoundary.capacity _
  have u : (panel p).P=Tally.period d*16 := rfl
  have eq : ForwardPace.scale d=(panel p).P := ForwardSlice.period p
  change ForwardPace.scale d*(d+1)≤_
  rw [eq,opening]
  have v := Nat.mul_le_mul_left (panel p).P (by omega : d≤(panel p).P)
  rw [Nat.mul_succ]
  omega

theorem header (p : Program) (w : Word) :
    setup p.size (data p).length ((code p).row w)=device p :=
  ForwardPace.loaded (ForwardPace.current p w)

theorem ready (p : Program) (w : Word) :
    Active (initial p w)
      (arm (device p) (beat p (limit 0 w)) ((code p).row w)) := by
  refine ⟨0,0,Fin.ext (by simp [initial,Queue.phase]),?_,?_,
    Int.le_of_lt (ForwardQueue.clearance p _),Int.le_refl _⟩
  · simp [arm,ForwardSlice.period,initial,shape,Queue.phase,beat]
  simp only [arm,ForwardSlice.period,zero,Queue.encoded,beat,Nat.pow_zero,Nat.mul_one,initial]

variable {p : Program} {w : Word} {B : Nat}

theorem initialScale (h : Span.covers ((code p).row w) B) :
    magnitude ((code p).row w) B=beat p (limit 0 w) := by
  rw [Queue.encoded] at h
  rw [magnitude,Queue.encoded,Span.binaryWidth h,Span.binary]
  rfl

theorem shared {u : Word} {C : Nat} (h : Span.covers ((code p).row w) B)
    (g : Span.covers ((code p).row u) C) (e : w.length=u.length) :
    magnitude ((code p).row w) B=magnitude ((code p).row u) C := by
  rw [initialScale h,initialScale g,limit,limit,e]

/-- The support scale can equivalently be the least enclosing
dyadic band with the edge strictly beyond the inner half-band. -/
def enclosure (x : Row) (C : Nat) :=
  (∀ i : Int, i< -↑(2*C:Nat)-2 → x i=false) ∧ ∃ i< -(C:Int)-2, x i=true

theorem enclosed (p : Program) (w : Word) (i : Nat) :
    enclosure ((code p).row w) (2^i) ↔ beat p (limit 0 w)=2^i := by
  let W := 2*((panel p).P*Queue.launch 0 w)
  let V := beat p (limit 0 w)
  have y : Span.leading W=V := Span.binary p 0 w
  have v : V<W := by
    have a := Timed.Binary.half 0 w
    have z : 0<(panel p).P := (panel p).e.positive (panel p).i
    have b := Nat.mul_lt_mul_of_pos_left a z
    unfold V W beat
    rw [Nat.mul_left_comm]
    exact b
  have q : W≤2*V := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Queue.range 0 w).2)
  have m := Span.binaryEdge p 0 w
  rw [Queue.encoded]
  constructor
  · rintro ⟨s,j,k,t⟩
    have a : W≤2*2^i := by
      by_cases g : W≤2*2^i
      · exact g
      have f := s (-(W:Int)-2) (by omega)
      exact False.elim (by rw [m.1] at f;contradiction)
    have b : 2^i<W := by
      by_cases g : 2^i<W
      · exact g
      have f := m.2 j (by unfold W at g;omega)
      rw [t] at f;contradiction
    exact y.symm.trans (Span.dyadic b a)
  intro h
  change V=2^i at h
  refine ⟨fun j a => m.2 j ?_, -(W:Int)-2,by omega,m.1⟩
  unfold W at q
  omega

end Rule30.ForwardDelay
