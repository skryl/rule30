import Rule30.QueueDialGlintReturn

/-! Pop on the proper prefix of the selected marks. Append on all
marks as of entry. Keep the same mask until the wait ends, ignoring
new marks for this wait. No depth, date or width is supplied. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Glint
open Pulse (Word)
open Gong (release)
open Ruler (frame)
local notation "seed" => Anchor.seed
local notation "depth" => Anchor.depth
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def pop (x : Row) (s : Nat) (b : Bool) (t : Nat) :=
  ∃z,pick x s z ∧ read x s z=some b ∧
    wait x (before x s z) (if b then 1 else 5) s t

def amount (answer : Option Bool) (b : Bool) :=
  if answer=none then 2+b.toNat else 4+2*b.toNat

def push (x : Row) (s : Nat) (b : Bool) (t : Nat) :=
  ∃z,pick x s z ∧ wait x (allRays x s) (amount (read x s z) b) s t

def write (x : Row) : Word → Nat → Nat → Prop
  | [],s,t => t=s
  | b::v,s,t => ∃u,push x s b u ∧ write x v u t

def atHead (n : Nat) (b : Bool) := 3*n+(if b then 3 else 1)

theorem index (n : Nat) (b : Bool) (v : Word) :
    ∃k,release (3*n) (b::v)=2^(atHead n b)*(2*k+1) := by
  cases b
  · refine ⟨1+2*body v,?_⟩
    simp only [atHead,Bool.false_eq_true,if_false]
    rw [release,body,Nat.pow_succ,Nat.mul_assoc]
    congr 1;simp;omega
  refine ⟨body v/2,?_⟩
  simp only [atHead,if_true]
  rw [release,body,Nat.pow_add _ _ 3,Nat.mul_assoc,twice]
  congr 1;simp;omega

variable (w : Word)

theorem popped (n : Nat) (c : Bool) (v : Word) (b : Bool) (t : Nat) :
    pop (seed w) (release (3*n) (c::v)) b t ↔ b=c ∧ t=release (3*(n+1)) v := by
  obtain ⟨k,g⟩ := index n c v
  have a := selected w _ _ k g
  have l : 2^(atHead n c)≤release (3*n) (c::v) := by
    rw [g];exact Nat.le_mul_of_pos_right _ (by omega)
  have f : wait (seed w) (before (seed w) (release (3*n) (c::v)) (depth w (atHead n c)))
      (if c then 1 else 5) (release (3*n) (c::v)) t ↔ t=release (3*(n+1)) v := by
    rw [front _ _ _ l,waits,Nat.mul_succ 3 n,←Gauge.gap _ c,atHead]
    cases c <;> simp [Nat.pow_add] <;> omega
  constructor
  · rintro ⟨z,h,e,y⟩
    rw [decoded _ _ _ _ h,List.head?_cons] at e
    obtain rfl := Option.some.inj e
    rw [unique _ _ _ _ h a] at y
    exact ⟨rfl,f.mp y⟩
  rintro ⟨rfl,h⟩
  exact ⟨_,a,decoded _ _ _ _ a,f.mpr h⟩

theorem pushed (n : Nat) (v : Word) (b : Bool) (t : Nat) :
    push (seed w) (release (3*n) v) b t ↔ t=release (3*n) (v++[b]) := by
  have p : 0<release (3*n) v := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have f : wait (seed w) (allRays (seed w) (release (3*n) v)) (amount v.head? b)
      (release (3*n) v) t ↔ t=release (3*n) (v++[b]) := by
    rw [Orbit.added]
    cases v with
    | nil =>
      have e : 2^(3*n+1)=release (3*n) [] := by rw [Nat.pow_succ];rfl
      rw [rear w (3*n+1) _ (by rw [e];omega) (Nat.le_of_eq e.symm),waits,
        Nat.pow_succ,amount,Pin.span]
      cases b <;> simp <;> omega
    | cons c v =>
      obtain ⟨l,e⟩ := Orbit.liveBounds (3*n) c v
      rw [rear w _ _ l e,waits,amount,if_neg (by simp)]
      rfl
  constructor
  · rintro ⟨z,g,h⟩
    rw [decoded _ _ _ _ g] at h
    exact f.mp h
  intro h
  obtain ⟨i,k,y⟩ := Ruler.decompose _ p
  have a := selected w _ _ _ y
  exact ⟨_,a,by rw [decoded _ _ _ _ a];exact f.mpr h⟩

theorem written (n : Nat) (v a : Word) (t : Nat) :
    write (seed w) a (release (3*n) v) t ↔ t=release (3*n) (v++a) := by
  induction a generalizing v with
  | nil => simp [write]
  | cons b a ih =>
    rw [write]
    simp only [pushed]
    constructor
    · rintro ⟨u,rfl,h⟩
      simpa using (ih (v++[b])).mp h
    intro h
    exact ⟨_,rfl,(ih _).mpr (by simpa using h)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Glint
