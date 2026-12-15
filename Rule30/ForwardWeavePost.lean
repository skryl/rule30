import Rule30.ForwardWeaveTape

/-!
Posts describe successive physical arrivals at the ray where an
activation first met a departure from 01. The local operation receives
flags and messages in arrival order. It has no access to rank or date.
-/
namespace Rule30.ForwardWeave
open Rotor.Front.Pair.Compass
open Queue (launch)
open CTS (Program Config halted)
open Pulse (Word)
open ForwardWave (station flags arrive install Begin Action First)

/-- All numerical coordinates serve to certify the events. Each date
is the index of an emission from the fixed trigger on the moving ray. -/
structure Post (p : Program) (w : Word) where
  rank : Nat
  time : Nat → Nat
  positive : 0<time 0
  first : install p w rank (time 0)
  immediate : ∀ n, First p w rank (time n) (time (n+1))

namespace Post
variable {p : Program} {w : Word} {i j k n t : Nat} (c : Post p w)

def hit (n : Nat) := flags p w (c.time n) (station p c.rank)

def color (n : Nat) := ForwardWave.tint p w (c.time n) (station p c.rank)

theorem reached (n : Nat) : arrive p w c.rank (c.time n) := by
  cases n with
  | zero => exact c.first.1
  | succ n => exact (c.immediate n).2.1

theorem initial : c.hit 0=true := c.first.2

theorem date (n : Nat) : c.time n=c.time 0+2^c.rank*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [(c.immediate n).unique (ForwardWave.meet (c.reached n)),ih,Nat.mul_succ,
      Nat.add_assoc]

theorem grade : c.color 1=c.rank%3 := by
  exact ForwardWave.color c.first (by rw [c.date 1,Nat.mul_one];exact Nat.le_refl _)

theorem ordered (h : i<j) : c.time i<c.time j := by
  rw [c.date i,c.date j]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h (Nat.two_pow_pos _)) _

theorem together (h : c.time i=c.time j) : i=j := by
  by_cases x : i<j
  · have := c.ordered x;omega
  by_cases x : j<i
  · have := c.ordered x;omega
  omega

/-- Every enabled pulse after activation occurs in the event list. -/
theorem full (h : c.time 0≤t) (m : arrive p w c.rank t) :
    ∃ n, c.time n=t := by
  have u := (ForwardWave.cadence c.first (t-c.time 0)).mp
    (by rw [Nat.add_sub_of_le h];exact m)
  obtain ⟨n,v⟩ := u
  exact ⟨n,by rw [c.date,←v,Nat.add_sub_of_le h]⟩

/-- Existence of an arrival sequence is proved with the date formula.
Every choice satisfying the physical definition gives this sequence. -/
def locate (e : install p w j t) (u : 0<t) : Post p w where
  rank := j
  time := fun n => t+2^j*n
  positive := by simpa
  first := by simpa using e
  immediate := by
    intro n
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ForwardWave.meet ((ForwardWave.cadence e _).mpr (Nat.dvd_mul_right _ _))

theorem locate_time (e : install p w j t) (u : 0<t) : (locate e u).time 0=t :=
  by simp [locate]

theorem create (e : install p w j t) (u : 0<t) :
    ∃ d : Post p w, d.rank=j ∧ d.time 0=t := ⟨locate e u,rfl,locate_time ..⟩

theorem same {d : Post p w} (h : c.time 0=d.time 0) : c=d := by
  have l := c.first
  rw [h] at l
  have y := ForwardWave.contactUnique l d.first
  have z : c.time=d.time := by
    funext n
    rw [c.date,d.date,h,y]
  cases c
  cases d
  simp only at y z
  subst_vars
  rfl

theorem present (n : Nat) : 0<c.time n := by
  rw [c.date]
  exact Nat.lt_of_lt_of_le c.positive (Nat.le_add_right ..)

/-- An activation sent on a continuing pulse. Its destination is the
first subsequent departure, since d.first requires passage at all earlier
sites along the very same physical strip. -/
structure Gate (d : Post p w) (n : Nat) : Prop where
  through : c.hit n=false
  contact : c.time n=d.time 0

theorem gate (n : Nat) (u : c.hit n=false) : ∃ d, c.Gate d n := by
  obtain ⟨j,k⟩ := ForwardWave.level w (c.time n)
  obtain ⟨d,_,e⟩ := create (p:=p) (ForwardWave.installed.mpr k) (c.present n)
  exact ⟨d,u,e.symm⟩

variable {c} {d : Post p w}

theorem Gate.deeper (g : c.Gate d n) : c.rank<d.rank := by
  have z := c.reached n
  rw [g.contact] at z
  have v := (ForwardWave.atMost (ForwardWave.installed.mp d.first)).mp
    (ForwardWave.arrives.mp z)
  by_cases y : c.rank=d.rank
  · have u := g.through
    rw [hit,g.contact,y] at u
    have q := d.initial
    rw [hit,u] at q
    contradiction
  omega

theorem Gate.sent (g : c.Gate d n) (j : Nat) : ∃ i, c.time i=d.time j ∧ c.hit i=false := by
  have h : station p c.rank<station p d.rank := ForwardWave.deeper p g.deeper
  have a := d.reached j
  have z : arrive p w c.rank (d.time j) :=
    fun k l v => a k l (by omega)
  have e : c.time 0≤d.time j := by
    rw [d.date,←g.contact,c.date n]
    omega
  obtain ⟨i,y⟩ := c.full e z
  exact ⟨i,y,by rw [hit,y];exact a _ (ForwardWave.reaches p _) h⟩

variable {α : Type} {x y z : Nat → α}

/-- Only pass-through pulses of the parent can deliver data to the child.
Every arrival at the child is covered, with the same launch identity.
The stream functions describe communication, not local storage. -/
structure Link (c d : Post p w) (n : Nat) (x y : Nat → α) : Prop extends Gate c d n where
  wire : ∀ j, ∃ i, c.time i=d.time j ∧ c.hit i=false ∧ y j=x i

theorem Gate.wire (g : c.Gate d n) (x : Nat → α) : ∃ y, Link c d n x y := by
  exact ⟨fun j => x (g.sent j).choose,g,fun j =>
    ⟨_,(g.sent j).choose_spec.1,(g.sent j).choose_spec.2,rfl⟩⟩

theorem Link.value (g : Link c d n x y) (h : c.time i=d.time j) : y j=x i := by
  obtain ⟨k,v,_,e⟩ := g.wire j
  exact e.trans (congrArg x (c.together (v.trans h.symm)))

theorem Link.unique {e : Post p w} (g : Link c d n x y) (h : Link c e n x z) :
    d=e ∧ y=z := by
  obtain rfl := d.same (g.contact.symm.trans h.contact)
  exact ⟨rfl,funext fun j => (g.value (g.wire j).choose_spec.1).trans
    (h.value (g.wire j).choose_spec.1).symm⟩

theorem Link.inherit (g : Link c d n x y) (f : Nat → α) (h : ∀ i, x i=f (c.time i)) :
    ∀ j, y j=f (d.time j) := by
  intro j
  obtain ⟨i,r,_,z⟩ := g.wire j
  rw [z,h,r]

end Post
end Rule30.ForwardWeave
