import Rule30.CompassBellOrbit
import Rule30.CompassRingPeakBand

/-!
A first-pass receiver on Bell for every table and terminal payload.
Start on the first blank record and take successive pairs. A colour
jump of plus or minus one selects the earlier record. Read the head,
the empty flag and the actual Bell gate there.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest
open HeadPilot (q live)
open Ring.Peak (crest Link jump level gap)
open Pulse (Word)
open Plan (Target)

def unitJump (d : Nat) : Prop := d=1 ∨ d=12

def port (x : Row) (t : Nat) : Option Bool :=
  if q.after x t 2 then none else some (q.after x t 15)

def raw (x : Row) (t : Nat) := gate (q.after x t)

theorem physical (x : Row) (t : Nat) : raw x t=atTime x (32*t) := Bell.physical x (32*t)

/-- The earlier observation is buffered while waiting for one
more record. At most the previous record's finite display is saved. -/
inductive Fetch (x : Row) : Nat → Nat → Option Bool → Bool → Prop
  | get {t u} : Link x t u → unitJump (jump x t u) → Fetch x t u (port x t) (raw x t)
  | more {t u v b g} : Link x t u → ¬unitJump (jump x t u) →
      Fetch x u v b g → Fetch x t v b g

variable {x : Row} {t u v r j z s : Nat} {b c : Option Bool} {g h : Bool}
  {p : Target} {w : Word}

theorem Fetch.forward (f : Fetch x t u b g) : t<u := by
  induction f with
  | get h _ => exact h.before
  | more h _ _ ih => exact Nat.lt_trans h.before ih

theorem Fetch.unique (f : Fetch x t u b g) (a : Fetch x t v c h) : u=v ∧ b=c ∧ g=h := by
  induction f with
  | get l y =>
    cases a with
    | get m _ => exact ⟨l.unique m,rfl,rfl⟩
    | more m n _ => cases l.unique m;contradiction
  | more l y _ ih =>
    cases a with
    | get m _ => cases l.unique m;contradiction
    | more m _ a => cases l.unique m;exact ih a

theorem relevant (k : Nat) : unitJump (2^k%13) ↔ 6∣k := by
  have a : ∀ v : Fin 12,unitJump (2^v.val%13) ↔ 6∣v.val := by
    unfold unitJump
    decide +kernel
  rw [Ring.Peak.revolving,a ⟨k%12,Nat.mod_lt _ (by decide)⟩]
  dsimp
  omega

theorem select (a : 0<s) (f : Link (live s) t u) :
    unitJump (jump (live s) t u) ↔ 6∣level (s+t) := by
  rw [((Ring.Peak.pair_iff a).mp f).2,Ring.Peak.subtract,gap,relevant]

theorem height (p : Target) (z j : Nat) (w : Word) :
    level (launch p z j w)=6*j := by
  have a := (shape p z j w).2
  have pos : 0<launch p z j w := Nat.mul_pos (positive j) (Nat.succ_pos _)
  apply Gray.selected (m:=body p z j w/2)
  rw [Nat.sub_add_cancel pos,launch,unit,show 2*(body p z j w/2)+1=body p z j w+1 by omega]

structure Ready (p : Target) (z s t r j : Nat) (w : Word) : Prop where
  positive : 0<s
  base : s+r=launch p z j w
  short : r<unit j
  below : t≤r
  first : crest (live s) t
  clear : ∀ i,t≤i → i<r → crest (live s) i → ¬6∣level (s+i)

theorem ready (p : Target) (z : Nat) (w : Word) :
    Ready p z (launch p z 0 w) 0 0 0 w :=
  ⟨Nat.mul_pos (positive 0) (Nat.succ_pos _),rfl,positive 0,Nat.le_refl _,
    fun _ h => absurd h (Nat.not_lt_zero _),fun _ _ h => absurd h (Nat.not_lt_zero _)⟩

theorem Ready.pair (a : Ready p z s t r j w) : Link (live s) r (r+unit j) := by
  apply (Ring.Peak.pair_iff a.positive).mpr
  rw [gap,a.base,height]
  exact ⟨a.short,rfl⟩

theorem Ready.load {t : Nat} (a : Ready p z s t r j w) :
    Fetch (live s) t (r+unit j) w.head? (armed p j && decide (w.head?=some true)) := by
  by_cases e : t=r
  · subst t
    have b := Fetch.get a.pair ((select a.positive a.pair).mpr
      (by rw [a.base,height];exact Nat.dvd_mul_right ..))
    have rowNow : q.after (live s) r=row p z j w := by rw [Ring.advance,a.base,row]
    have data : port (live s) r=w.head? := by
      rw [port,rowNow,empty]
      cases w with
      | nil => rfl
      | cons b w => rw [head];rfl
    rw [data,raw,rowNow,evaluate (display ..)] at b
    exact b
  have l := Ring.Peak.following a.positive a.first
  have lt := Nat.lt_of_le_of_ne a.below e
  have u : t+gap (s+t)≤r :=
    Nat.le_of_not_lt (fun g => l.next r lt g a.pair.first)
  refine .more l (fun y => a.clear t (Nat.le_refl _) lt a.first ((select a.positive l).mp y)) ?_
  exact Ready.load ⟨a.positive,a.base,a.short,u,l.last,
    fun i h => a.clear i (Nat.le_trans (Nat.le_of_lt l.before) h)⟩
termination_by r-t
decreasing_by have := l.before;omega

theorem Ready.next {b : Bool} (a : Ready p z s t r j (b::w)) :
    Ready p z s (r+unit j) (r+skip p j b w) (j+1) w := by
  have E : s+(r+skip p j b w)=launch p z (j+1) w := by
    rw [←Nat.add_assoc,a.base,endpoint]
  have h := small p j b w.head?
  have small' : r+skip p j b w<unit (j+1) := by
    have lim := Nat.mul_le_mul_left (unit j) (show cost p j b w.head?≤63 by omega)
    have := a.short
    rw [skip,stepUnit]
    omega
  have up : unit j≤skip p j b w := Nat.le_mul_of_pos_right _ h.1
  have dest : crest (live s) (r+skip p j b w) := by
    apply (Ring.Peak.record_iff a.positive).mpr
    rw [gap,E,height]
    exact small'
  refine ⟨a.positive,E,small',Nat.add_le_add_left up _,a.pair.last,?_⟩
  intro i lo hi y div
  have d := (Ring.Peak.higher a.positive).mp (y r (Nat.lt_of_lt_of_le a.pair.before lo))
  have e := (Ring.Peak.higher a.positive).mp (dest i hi)
  rw [a.base,height] at d
  rw [E,height] at e
  omega

inductive Reads (x : Row) (p : Target) : Nat → Nat → Word → Prop
  | endOf {t u j} : Fetch x t u none false → Reads x p j t []
  | bit {t u j b w} : Fetch x t u (some b) (armed p j && b) →
      Reads x p (j+1) u w → Reads x p j t (b::w)

theorem Ready.all (a : Ready p z s t r j w) : Reads (live s) p j t w := by
  induction w generalizing t r j with
  | nil => exact .endOf (by simpa using a.load)
  | cons b w ih => exact .bit (by simpa using a.load) (ih a.next)

theorem stream (p : Target) (z : Nat) (w : Word) :
    Reads ((code p z).row w) p 0 0 w := by
  rw [encoded,row]
  exact (ready p z w).all

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest
