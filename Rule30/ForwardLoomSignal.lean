import Rule30.ForwardLoomArchive

/-!
Only a first renewed arrival carries the activation, which may be
labelled by a coincidence on the activation burst. The physical zero
at the receiving site identifies the end of the handoff.
-/
namespace Rule30.ForwardLoom
open Rotor.Front.Pair.Compass
open CTS (Program Config)
open Pulse (Word)
open Queue (launch)
open ForwardWave (station period flags arrive install Begin)
open ForwardWeave (Post)

open Relay (Active)
open ForwardWave (first enabled)
open ForwardWeave (cell date)

abbrev Mode (p : Program) := Option (Fin p.size)

def target {p : Program} (m : Mode p) (q : Config p) :=
  match m with
  | none => q.tape=[]
  | some k => q.phase=k ∧ q.tape.head?=some true

def Relay.tag {p : Program} {w : Word} (r : Relay p w) (m : Mode p) :=
  match m with
  | none => Contact r.x
  | some k => r.phase=k ∧ r.b=true

variable {p : Program} {w u : Word} {r v : Relay p w} {q : Config p} {m : Mode p}
  {n s i j : Nat}

theorem Relay.Reads.marked (h : r.Reads n u q) (k : Fin p.size) :
    r.tag (some k) ↔ target (some k) q := by
  by_cases g : q.tape=[]
  · simp [tag,target,h.head,g]
  cases y : q.tape with
  | nil => contradiction
  | cons b t => simp [tag,target,h.head,h.phase g,y]

theorem Relay.Reads.touched (h : r.Reads n u q) :
    r.tag none ↔ n=u.length := by rw [tag,h.data,contact]

theorem Relay.Reads.sound (h : r.Reads n u q) (b : r.tag m) : target m q := by
  cases m with
  | some k => exact (h.marked k).mp b
  | none =>
    change q.tape=[]
    rw [←h.rest]
    exact List.drop_eq_nil_of_le (by rw [h.touched.mp b];exact Nat.le_refl _)

theorem Relay.Reads.fires (h : r.Reads n u q) (e : n≤u.length) (b : target m q) :
    r.tag m := by
  cases m with
  | some k => exact (h.marked k).mpr b
  | none =>
    change q.tape=[] at b
    have l := congrArg List.length (h.rest.trans b)
    rw [List.length_drop,List.length_nil] at l
    exact h.touched.mpr (by omega)

/-- For the empty convention it is the first empty tape that gives the
coincidence. At later stages the probe has moved beyond the rear. -/
theorem Relay.Active.fires (g : Active n r)
    (b : target m (iterateSource CTS.next (CTS.initial p w) n)) :
    ∃ i, ∃ z : Relay p w, Active i z ∧ z.tag m := by
  induction g with
  | first a => exact ⟨_,_,.first a,a.reads.fires (Nat.zero_le _) b⟩
  | @next r v n g a ih =>
    obtain ⟨u,h⟩ := g.reads
    rw [Relay.after] at b
    by_cases e : n<u.length
    · exact ⟨_,_,.next g a,(a.step h).fires (by rw [List.length_append];omega) b⟩
    cases m with
    | some k => exact ⟨_,_,.next g a,((a.step h).marked k).mpr b⟩
    | none => exact ih (h.rest.symm.trans (List.drop_eq_nil_of_le (by omega)))

/-- A signal traverses only the ordinary 01 cells of the carrier.
The last raw test, on a retained copy of the label, reads the written
bit at the contact. Site, station, time and rank are not alarm inputs. -/
structure Crossing (r : Relay p w) (s i : Nat) : Prop where
  first : s=r.post.time 1
  west : station p r.post.rank<i
  reached : enabled (flags p w s) (ForwardWave.first p) i=true

theorem Crossing.ends (a : r.Pass v) (c : Crossing r s i) :
    cell p w s i=false ↔ i=station p v.post.rank := by
  have y := c.first.trans a.carrier.contact
  have l := c.reached
  rw [y] at l ⊢
  have e := v.post.first
  have z := (ForwardWave.enabled_iff ..).mp l
  have k := (e.bound (ForwardWave.reaches p v.post.rank)).mp z.2
  constructor
  · intro b
    exact (ForwardWeave.dark e.1 z.1 k b).1
  rintro rfl
  rw [ForwardWeave.written l,e.2]
  rfl

theorem Relay.Pass.zero (a : r.Pass v) :
    Crossing r (v.post.time 0) (station p v.post.rank) ∧
    cell p w (v.post.time 0) (station p v.post.rank)=false := by
  have z := ForwardWeave.reached (v.post.reached 0) (ForwardWave.reaches p _) (Nat.le_refl _)
  exact ⟨⟨a.carrier.contact.symm,ForwardWave.deeper p a.carrier.deeper,z⟩,by
    rw [ForwardWeave.written z,v.post.first.2];rfl⟩

/-- Diagnostic on the local transmission test. No admission beyond a
single reversed interior reading is possible, regardless of later cells. -/
theorem Relay.Pass.necessary (a : r.Pass v) (s : Nat) (y : s=r.post.time 1)
    (l : station p r.post.rank<i) (d : i<station p v.post.rank)
    (tests : Nat → Bool) (flip : tests i≠flags p w s i) :
    enabled tests (first p) (station p v.post.rank)=false := by
  rw [y,a.carrier.contact] at flip
  have x := v.post.first.necessary (Nat.le_trans (ForwardWave.reaches p _) (Nat.le_of_lt l)) d tests flip
  cases e : enabled tests (first p) (station p v.post.rank)
  · rfl
  exact False.elim (x ((ForwardWave.enabled_iff ..).mp e).2)

end Rule30.ForwardLoom
