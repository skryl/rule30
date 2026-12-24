import Rule30.QueueDialArcMirror
import Rule30.QueueDialArcPop

/-! Reuse the one travelling marker for all appends. The old record
bit indicates an empty tail when the first symbol is written. After
that each write necessarily starts on a live word. -/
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

def write (x : Row) : Bool → Word → Nat → Nat → Prop
  | _,[],s,t => t=s
  | a,b::v,s,t => ∃u,push x s a b u ∧ write x false v u t

variable (w : Word)

theorem pushed (n : Nat) (v : Word) (a b : Bool) (t : Nat) (h : a=true ↔ v=[]) :
    push (seed w) (release (3*n) v) a b t ↔ t=release (3*n) (v++[b]) := by
  have l : 0<release (3*n) v := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  rw [sameBurst w _ _ _ _ l (by rw [Orbit.decode,List.head?_eq_none_iff];exact h),
    Orbit.appended,Orbit.added]

theorem written (n : Nat) (v r : Word) (a : Bool) (t : Nat) (h : a=true ↔ v=[]) :
    write (seed w) a r (release (3*n) v) t ↔ t=release (3*n) (v++r) := by
  induction r generalizing v a with
  | nil => simp [write]
  | cons b r ih =>
    have f := ih (v++[b]) false (by simp)
    rw [write]
    simp only [pushed w n v a b _ h]
    constructor
    · rintro ⟨u,rfl,y⟩
      simpa using f.mp y
    intro y
    exact ⟨_,rfl,f.mpr (by simpa using y)⟩

theorem appended (p : CTS.Program) (n : Nat) (v : Word) (b : Bool) (t : Nat) :
    write (seed w) (flag b v) (production p (3*n) b) (release (3*(n+1)) v) t ↔
      t=release (3*(n+1)) (v++production p (3*n) b) := by
  cases b
  · simp [production,write]
  exact written w _ _ _ _ _ (by simp [flag])

theorem advanced (p : CTS.Program) {n q f : Nat} (h : set (seed w) n q f) (c : Bool) (v : Word)
    (z k t : Nat) :
    (∃b a u,pop (seed w) q f (release (3*n) (c::v)) z b a u ∧
      k=factor b ∧ write (seed w) a (production p (3*n) b) u t) ↔
      z=depth w (Glint.atHead n c) ∧ k=factor c ∧ t=release (3*(n+1)) (v++production p (3*n) c) := by
  constructor
  · rintro ⟨b,a,u,g,y,e⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := (popped w h c v z b a u).mp g
    exact ⟨rfl,y,(appended ..).mp e⟩
  rintro ⟨rfl,rfl,e⟩
  exact ⟨_,_,_,(popped w h c v _ _ _ _).mpr ⟨rfl,rfl,rfl,rfl⟩,rfl,(appended ..).mpr e⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Arc
