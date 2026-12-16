import Rule30.CompassQueueDiagonalPair

/-!
An obstruction at velocity +1 for the original Queue.

A bounded lower ray sees the same entire history on suitable quiet
and marked inputs. Even giving an alarm that history, the input
length and an initial input prefix, an always-on predicate at a
periodic phase of the moving row cannot succeed. This does not
apply to a detector at a fixed physical site, which visits rays
tending to minus infinity.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Diagonal

open Pulse (Word)
open Ruler (frame)
open Plan (Target)
open CTS (initial next Program)

def load (q : Program) (c : Packing) (w : Word) := (code q).row (c.bits w)

/-- All times and all positions on or east of physical site t−k. -/
def eastern (k : Nat) (x : Row) : Nat → Row := fun t i =>
  if -(k:Int)≤i then frame x t i else false

variable (p : Target) (q : Program) (c : Packing)

theorem horizon (k : Nat) : (panel q).tap k< -(k:Int) := by
  have := ((panel q).e.bounds ((panel q).i+k)).1
  change 0-(↑((panel q).e.distance ((panel q).i+k)):Int)< -↑k
  omega

theorem common {u v : Word} {d k : Nat}
    (e : body (c.bits v)=body (c.bits u)+d) (h : 2^k ∣ d) :
    eastern k (load q c u)=eastern k (load q c v) := by
  obtain ⟨a,rfl⟩ := h
  have same (r : Int) (b : -(k:Int)≤r) : load q c u r=load q c v r := by
    have f := horizon q k
    have g : launch 0 (c.bits v)=launch 0 (c.bits u)+2^k*a := by
      rw [formula,formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul,e];omega
    rw [load,load,encoded,encoded,install,install,Panel.deck,Panel.deck,g]
    exact ((panel q).periodic _ _ _ _ (by omega)).symm
  funext t i
  rw [eastern,eastern]
  split
  · exact Ruler.same same _ _ (by assumption)
  rfl

def Hit (p : Target) (w : Word) := Halts next p.marked (initial p.prog w)

/-- On the quiet orbit a positive delay divisible by the arbitrary
modulus reaches the entire marked row in the east-moving frame. -/
theorem shadow (k m : Nat) (h : 0<m) :
    ∃ u v : Word, ∃ t : Nat, u.length=v.length ∧ k≤u.length ∧
      u.take k=v.take k ∧ ¬Hit p u ∧ Hit p v ∧
      eastern k (load q c u)=eastern k (load q c v) ∧
      0<t ∧ m ∣ t ∧ frame (load q c u) t=load q c v := by
  obtain ⟨u,v,d,l,z,b,n,a,g,y,w,f⟩ := pair p c k m h
  have pos := (panel q).e.positive (panel q).i
  refine ⟨u,v,(panel q).P*d,l,z,b,n,a,common q c g f,Nat.mul_pos pos y,
    Nat.dvd_mul_left_of_dvd w _,?_⟩
  have e := nested q (c.bits u) (c.bits v) (by omega)
  rw [show body (c.bits v)-body (c.bits u)=d by omega] at e
  exact e

/-- Arbitrary memory on the whole eastern region is insufficient,
even with input length and an arbitrary fixed input prefix. -/
theorem noEastern (k : Nat)
    (A : Word → Nat → (Nat → Row) → Prop) :
    ¬∀ w, Hit p w ↔ A (w.take k) w.length (eastern k (load q c w)) := by
  intro h
  obtain ⟨u,v,_,l,_,b,n,a,g,_⟩ := shadow p q c k 1 (by decide)
  exact n ((h u).mpr (by rw [b,l,g];exact (h v).mp a))

/-- A trajectory may use an arbitrary schedule and any amount of
history if it remains on or east of t−k. -/
theorem noPath (k : Nat) (site : Nat → Int) (lo : ∀ t : Nat, (t:Int)-↑k≤site t)
    (A : (Nat → Bool) → Prop) :
    ¬∀ w, Hit p w ↔ A (fun t => run (load q c w) t (site t)) := by
  intro h
  apply noEastern p q c k (fun _ _ f => A (fun t => f t (site t-↑t)))
  intro w
  rw [h]
  have g (t : Nat) : eastern k (load q c w) t (site t-↑t)=run (load q c w) t (site t) := by
    have := lo t
    rw [eastern,if_pos (by omega),frame,Int.sub_add_cancel]
  simp only [g]

/-- The query has access to the entire current moving row. In
particular it can inspect any finite or infinite continuation from
there. Its absolute clock is the time residue. -/
theorem noPeriodic (k m : Nat) (pos : 0<m)
    (A : Word → Nat → (Nat → Row) → Nat → Row → Prop) :
    ¬∀ w, Hit p w ↔ ∃ t, A (w.take k) w.length (eastern k (load q c w))
      (t%m) (frame (load q c w) t) := by
  intro h
  obtain ⟨u,v,_,l,_,b,n,a,g,_,⟨j,rfl⟩,f⟩ := shadow p q c k m pos
  obtain ⟨s,e⟩ := (h v).mp a
  exact n ((h u).mpr ⟨m*j+s,by rw [b,l,g,Nat.mul_add_mod_self_left,Ruler.add,f];exact e⟩)

/-- Ordinary Queue on any marked target, with unrestricted per-phase
tests on the entire east-moving row. -/
theorem plain (m : Nat) (pos : 0<m) (A : Nat → Row → Prop) :
    ¬∀ w, Hit p w ↔ ∃ t, A (t%m) (frame ((code p.prog).row w) t) :=
  noPeriodic p p.prog raw 0 m pos (fun _ _ _ => A)

/-- Same obstruction for the compiled Siren input on ordinary Queue. -/
theorem flags (m : Nat) (pos : 0<m) (A : Nat → Row → Prop) :
    ¬∀ w, Hit p w ↔ ∃ t, A (t%m) (frame (Siren.input p w) t) :=
  noPeriodic p (Siren.target p).prog siren 0 m pos (fun _ _ _ => A)

end Rule30.Rotor.Front.Pair.Compass.Queue.Diagonal
