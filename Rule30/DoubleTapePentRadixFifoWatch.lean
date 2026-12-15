import Rule30.DoubleTapePentRadixFifoLoop
import Rule30.DoubleTapePentWatchBoard

/-!
One observation, one compensating move and one FIFO operation.
Only a zero opening at the first of these three passes reports.
The same timing applies on the far side of a slot intervention.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo
open Two.Feedback Routing.Op
set_option Elab.async false

abbrev Schedule := Nat → Block

def instruction (r : Block) : Watch.Instruction :=
  ⟨true,⟨table Watch.back,Watch.cost _,by rw [table_next];decide⟩,
    ⟨loop r,cost _,guard r⟩⟩
def plan (p : Schedule) : Watch.Program := fun i => instruction (p i)
def schedule (p : Schedule) := Watch.stream (plan p)
def row (p : Schedule) (q : State) := Watch.row (plan p) q
def Ready (p : Schedule) (i : Nat) (x : Row) (q : State) :=
  Stream.Ready (schedule p) (3*i) x q
def tail (p : Schedule) (i : Nat) := Stream.tape (schedule p) (3*i+3)
def state (p : Schedule) (i : Nat) (q : State) : Nat → State
  | 0 => q
  | n+1 => (loop (p (i+n))).next (state p i q n)

variable {p : Schedule} {x : Row} {i t : Nat} {q : State}

theorem start (p : Schedule) (q : State) : Ready p 0 (row p q) q :=
  Stream.start _ _

theorem Ready.before (h : Ready p i x q) :
    Stream.Ready (schedule p) (3*i+2) (run x 13132) q := by
  have e := Watch.advance (Watch.advance (p:=plan p) h)
  rw [←run_add,Watch.first,Watch.second] at e
  change Stream.Ready _ _ _ ((table (Watch.unturn true)).next ((Watch.sample true).next q)) at e
  rw [table_next,Watch.restore] at e
  exact e

theorem Ready.pass (h : Ready p i x q) :
    staged (p i) (run x 13677) (tail p i) (pins q) := by
  have a := h.before.prepared
  rw [schedule,Watch.third] at a
  have e := staged_at (r:=p i) (y:=tail p i) a h.before.2
  rw [←run_add] at e
  exact e

theorem Ready.step (h : Ready p i x q) :
    Ready p (i+1) (run x 19698) ((loop (p i)).next q) := by
  have a := h.pass.send
  rw [←run_add,←dispatch] at a
  rw [Ready,Nat.mul_succ]
  exact a

theorem Ready.later (h : Ready p i x q) (n : Nat) :
    Ready p (i+n) (run x (19698*n)) (state p i q n) := by
  induction n with
  | zero => simpa [state,run] using h
  | succ n ih =>
    rw [Nat.mul_succ,run_add,state,←Nat.add_assoc]
    exact ih.step

theorem Ready.trace (h : Ready p i x q) :
    run x 13677 (-253)=(pins q).1 ∧ run x 13677 (-250)=(pins q).2 ∧
    run x 13681 (-251)=(pins q).1 ∧ run x 13682 (-251)=(pins q).2 := by
  have e := h.pass.read
  rw [←run_add,←run_add] at e
  exact ⟨h.pass.pair.1,h.pass.pair.2,e⟩

theorem Ready.window (h : Ready p i x q) (l : t<19698) :
    Watch.alarm.fires (run x t) ↔ t=0 ∧ q=0 := by
  have e := Watch.present (p:=plan p) h
  rw [Watch.first] at e
  have d : Watch.alarm.fires x ↔ q=0 := Watch.Site.detect e
  by_cases k : t<6566
  · constructor
    · intro a
      have j := Watch.safe (p:=plan p) h k a
      subst t
      exact ⟨rfl,d.mp a⟩
    rintro ⟨rfl,g⟩;exact d.mpr g
  refine iff_of_false ?_ (by omega)
  intro a
  by_cases u : t<13132
  · rw [show t=6566+(t-6566) by omega,run_add] at a
    have g := Watch.advance (p:=plan p) h
    have j := Watch.safe g (by omega) a
    rw [j,run] at a
    have f := Watch.present g
    rw [Watch.second] at f
    exact f.miss (plan p i).first.guard a
  rw [show t=13132+(t-13132) by omega,run_add] at a
  have j := Watch.safe (p:=plan p) h.before (by omega) a
  rw [j,run] at a
  have f := Watch.present (p:=plan p) h.before
  rw [Watch.third] at f
  exact f.miss (plan p i).last.guard a

theorem Ready.report (h : Ready p i x q) (t : Nat) :
    Watch.alarm.fires (run x t) ↔ ∃ n,t=19698*n ∧ state p i q n=0 := by
  constructor
  · intro a
    have u := (h.later (t/19698)).window (t:=t%19698) (by omega)
    rw [←run_add,Nat.div_add_mod] at u
    obtain ⟨k,f⟩ := u.mp a
    exact ⟨_,by omega,f⟩
  rintro ⟨n,rfl,f⟩
  exact ((h.later n).window (t:=0) (by decide)).mpr ⟨rfl,f⟩

theorem report (p : Schedule) (q : State) (t : Nat) :
    Watch.alarm.fires (run (row p q) t) ↔ ∃ n,t=19698*n ∧ state p 0 q n=0 :=
  (start p q).report t

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo
