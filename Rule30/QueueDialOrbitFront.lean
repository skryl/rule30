import Rule30.QueueDialOrbitQueue

/-! One moving front reflector is retained across commands. Make four
round trips on a one or five on a zero. A marker released on entry
is chased on the final return, replacing the reflector at eight
times its distance. One step in this lane takes six ordinary ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Orbit
open Pulse (Word)
open Gong (release)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

open Beacon (Wall)

def slow (k : Nat) := (4*k+8)/9
def speed (b : Bool) := if b then Beacon.half else slow
def cost (b : Bool) := 10-2*b.toNat

theorem speedLimit (k : Nat) :
    slow k≤slow (k+1) ∧ slow (k+1)≤slow k+1 ∧ slow (k+9)=slow k+4 := by
  unfold slow;omega

theorem formed (s h : Nat) (b : Bool) (q : Wall) :
    Beacon.form (speed b) s (h*cost b) q ↔ q=⟨h*8,s+h*cost b+h*8⟩ := by
  cases b
  · rcases q with ⟨a,z⟩
    simp only [Beacon.form,speed,cost,Bool.false_eq_true,if_false,slow,
      Bool.toNat_false,Wall.mk.injEq]
    constructor
    · rintro ⟨e,f,g⟩
      by_cases l : h*8<a
      · have := f _ l;omega
      omega
    exact fun h => ⟨by omega,fun k l => by omega,by omega⟩
  rw [speed,if_pos rfl,Beacon.equal];rfl

def pop (f : Wall) (s : Nat) (b : Bool) (u : Nat) (a : Wall) :=
  Beacon.laps f s (if b then 4 else 5) u ∧ Beacon.form (speed b) s u a

theorem popped (f : Wall) (s : Nat) (b : Bool) (u : Nat) (a : Wall) (g : f.active s) :
    pop f s b u a ↔ u=f.dist*cost b ∧ a=⟨f.dist*8,s+u+f.dist*8⟩ := by
  have h : f.width*(if b then 4 else 5)=f.dist*cost b := by
    cases b <;> simp [Beacon.Wall.width,cost] <;> omega
  rw [pop,Beacon.measured _ _ _ _ g,h]
  exact and_congr_right fun e => by rw [e,formed]

theorem advanced (n : Nat) (a : Word) (b : Bool) (v : Word) (t : Nat)
    (f : Wall) (s : Nat) (q : Wall)
    (r : f.active s) (e : f.dist=2^(3*n)) (g : s=release (3*n) (b::v)) :
    (∃u,pop f s b u q ∧ write (Beacon.code.row []) a (s+u) t) ↔
      t=release (3*(n+1)) (v++a) ∧
      q=⟨2^(3*(n+1)),release (3*(n+1)) v+2^(3*(n+1))⟩ := by
  have h : s+f.dist*cost b=release (3*(n+1)) v := by
    rw [g,e,Nat.mul_succ];exact Gauge.gap ..
  have j : f.dist*8=2^(3*(n+1)) := by
    rw [e,Nat.mul_succ 3 n,Nat.pow_add _ _ 3]
  constructor
  · rintro ⟨u,l,m⟩
    obtain ⟨rfl,y⟩ := (popped _ _ _ _ _ r).mp l
    rw [h,j] at y
    rw [h,written] at m;exact ⟨m,y⟩
  rintro ⟨y,z⟩
  exact ⟨_,(popped _ _ _ _ _ r).mpr ⟨rfl,by rw [h,j,z]⟩,by rw [h,written,y]⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Orbit
