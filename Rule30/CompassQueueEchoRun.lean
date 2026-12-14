import Rule30.CompassQueueEchoStep

/-!
The marked-one and empty-tape reports use the main cursor only.
An inner search runs in a different mode and cannot report. At every
main launch the cursor points to the actual row of the installed
source state.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Echo
open CTS (Program Config initial next halted)
open Pulse (Word)
open Plan (Target)
open Ruler (frame add)

abbrev Test := Nat → Option Bool → Prop

inductive Reports (size d : Nat) (L : Trace) (test : Test) : Nat → Nat → Prop
  | seen {s i b z} : Read L s b z → test i b → Reports size d L test s i
  | follow {s i b t} : Command size d L s i b t →
      Reports size d L test t ((i+1)%size) → Reports size d L test s i

def Track {p : Program} (L : Trace) (s : Nat) (c : Config p) :=
  ∃ j, c.phase=phase p j ∧ Launch p L s j c.tape

def verdict {p : Program} (test : Test) (c : Config p) :=
  test c.phase.val c.tape.head?

variable {L : Trace} {s i t : Nat} {p : Program} {c : Config p} {test : Test}

theorem Track.report (h : Track L s c) (g : verdict test c) :
    Reports p.size (data p).length L test s c.phase.val := by
  obtain ⟨_,_,z⟩ := h
  exact .seen z.read g

theorem Track.advance {b : Bool} (h : Track L s c)
    (a : Command p.size (data p).length L s c.phase.val b t) :
    s<t ∧ Track L t (next c) ∧ (next c).phase.val=(c.phase.val+1)%p.size := by
  obtain ⟨j,v,g⟩ := h
  cases c with
  | mk i w =>
    dsimp only at v g a
    subst i
    cases w with
    | nil =>
      obtain ⟨_,r,_⟩ := a
      have := (g.exact.mp r).1
      contradiction
    | cons u w =>
      obtain ⟨_,rfl⟩ := (g.command _).mp a
      refine ⟨Nat.lt_add_of_pos_right (crossed ..).1,⟨j+3,Fin.ext (rotation p j),?_⟩,rfl⟩
      have e := g.advance
      cases u <;> simpa [next,production] using e

theorem Track.command (h : Track L s c) (ok : ¬halted c) :
    ∃ b t, Command p.size (data p).length L s c.phase.val b t := by
  obtain ⟨j,v,g⟩ := h
  rw [v]
  cases e : c.tape with
  | nil => exact False.elim (ok e)
  | cons b w =>
    rw [e] at g
    exact ⟨b,_,(g.command b).mpr ⟨rfl,rfl⟩⟩

theorem sound (h : Track L s c)
    (a : Reports p.size (data p).length L test s i) (e : i=c.phase.val) :
    Halts next (verdict test) c := by
  induction a generalizing c with
  | seen u v =>
    obtain ⟨_,_,z⟩ := h
    rw [e,(z.exact.mp u).1] at v
    exact ⟨0,v⟩
  | follow u _ ih =>
    rw [e] at u
    obtain ⟨_,f,k⟩ := h.advance u
    obtain ⟨m,a⟩ := ih f (by rw [e,k])
    exact ⟨m+1,a⟩

theorem complete (h : Track L s c) (a : Halts next (verdict test) c) :
    Reports p.size (data p).length L test s c.phase.val := by
  obtain ⟨m,u⟩ := a
  induction m generalizing c s with
  | zero => exact h.report u
  | succ m ih =>
    rw [iterateSource] at u
    by_cases z : halted c
    · rw [show next c=c by rw [next,z]] at u
      exact ih h u
    obtain ⟨b,t,v⟩ := h.command z
    obtain ⟨_,g,k⟩ := h.advance v
    refine .follow v ?_
    rw [←k]
    exact ih g u

def rows (d : Nat) (x : Row) : Trace := fun s => frame x (budget d s)

/-- Reading the table also uses only the original space-time diagram. -/
theorem header (d : Nat) (x : Row) (s : Nat) :
    Tally.stored d 1 (rows d x s)=
      List.ofFn (fun i : Fin d =>
        let t := budget d s+Tally.roll d 1
        run x t (↑i.val+1+↑t)) := by
  simp only [Tally.stored,rows,←add]
  rfl

theorem installed (p : Program) (w : Word) :
    Track (rows (data p).length ((code p).row w)) 0 (initial p w) := by
  refine ⟨0,Fin.ext (by simp [initial,phase]),?_⟩
  intro t
  rw [Nat.zero_add,rows,encoded]
  exact (panel p).clock (launch 0 w) t

theorem correct (p : Program) (w : Word) (test : Test) :
    Halts next (verdict test) (initial p w) ↔
      Reports p.size (data p).length (rows (data p).length ((code p).row w)) test 0 0 :=
  let h := installed p w
  ⟨complete h,fun z => sound h z rfl⟩

def atMark (mark : Nat) : Test := fun i b => i=mark ∧ b=some true

def atEnd : Test := fun _ b => b=none

theorem marked (p : Target) (w : Word) :
    Halts next p.marked (initial p.prog w) ↔
      Reports p.prog.size (data p.prog).length
        (rows (data p.prog).length ((code p.prog).row w)) (atMark p.mark.val) 0 0 := by
  rw [←correct]
  simp only [Halts,verdict,atMark,Target.marked,Fin.ext_iff]

theorem empty (p : Program) (w : Word) :
    Halts next halted (initial p w) ↔
      Reports p.size (data p).length (rows (data p).length ((code p).row w)) atEnd 0 0 := by
  rw [←correct]
  simp [Halts,verdict,atEnd,halted]

end Rule30.Rotor.Front.Pair.Compass.Queue.Echo
