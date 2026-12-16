import Rule30.MovingReelGaugeRun
import Rule30.CompassQueueFlareBack

/-!
An unbounded tape of cold writes followed by one fixed terminal
pulse. The four physical cells are monitored from tick zero.
-/
namespace Rule30.MovingReel.Gauge
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Flare (Base lit first bit)
open Rotor.Front.Pair.Compass.Queue.Flare.Back (past)
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (detector fires)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade (pull splice)

def heard (z : Row) (t : Nat) (p : Prop) :=
  (p → first z t) ∧ (¬p → ∀k,¬lit (run z k))

variable {z : Row} {a b : Bool} {u v : Word} {i t : Nat} {p : Prop}

theorem heard.shift (g : heard (run z i) t p) (e : ∀j<i,¬lit (run z j)) :
    heard z (i+t) p := by
  refine ⟨fun h=>(g.1 h).shift e,?_⟩
  intro h k
  by_cases w : k<i
  · exact e k w
  rw [←Nat.add_sub_of_le (Nat.le_of_not_gt w),run_add]
  exact g.2 h _

theorem heard.correct (g : heard z t p) : detector.eventually z ↔ p := by
  constructor
  · rintro ⟨k,f⟩
    exact Classical.byContradiction (fun h=>g.2 h k ((fires _).mp f))
  exact fun h=>⟨_,(fires _).mpr (g.1 h).1⟩

theorem At.report (h : At z a u) :
    heard z (143*u.length+163) (a=false ∧ true∉u) := by
  induction u generalizing z a with
  | nil =>
    cases a
    · rw [show z=check from h]
      exact ⟨fun _=>firstCheck,fun g=>False.elim (g ⟨rfl,by simp⟩)⟩
    exact ⟨fun g=>False.elim (by have := g.1;contradiction),fun _=>quiet h.west h.active⟩
  | cons b u ih =>
    rw [List.length_cons,Nat.mul_succ,show 143*u.length+143+163=143+(143*u.length+163) by omega,
      show (a=false ∧ true∉b::u)=((a || b)=false ∧ true∉u) by cases b <;> simp]
    exact (ih h.next).shift (fun _ l=>h.waiting (Nat.le_of_lt l))

theorem report (u : Word) : heard (seed u) (143*u.length+163) (true∉u) := by
  simpa using (show At (seed u) false u from rfl).report

theorem At.visit (h : At z a (u++v)) :
    At (run z (143*u.length)) (a || u.contains true) v := by
  induction u generalizing z a with
  | nil => simpa [run] using h
  | cons b u ih =>
    rw [List.cons_append] at h
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,run_add,List.contains_cons]
    simpa [Bool.or_assoc] using ih h.next

theorem pins (u : Word) (b : Bool) (v : Word) :
    let z := run (seed (u++b::v)) (143*u.length)
    z 9=u.contains true ∧ run z 132 5=b ∧ run z 143 9=(z 9 || run z 132 5) := by
  have g := (show At (seed (u++b::v)) false (u++b::v) from rfl).visit
  dsimp only
  rw [g.marker,g.input,g.next.marker,Bool.false_or]
  exact ⟨rfl,rfl,rfl⟩

def start (u : Word) : Int := -4106-4576*↑u.length

theorem left (u : Word) : Base (seed u) (start u) (246+start u) := by
  induction u with
  | nil =>
    have f : Base (run check 125) (-106) (246-39*7-106) := by
      rw [fitting.1]
      intro j l
      rw [lead,if_neg (by omega)]
      congr 1;omega
    intro j w
    unfold start at *
    rw [List.length_nil] at w ⊢
    change check j=_
    rw [past f _ (by omega)]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
  | cons b u ih =>
    have f : Base (run (seed (b::u)) 143) (start u) (246+start u) := by
      intro j l
      rw [seed,put,(pull _ _ _).1,splice,if_pos (by unfold start at l;omega)]
      exact ih _ l
    intro j w
    rw [past f _ (by unfold start at *;rw [List.length_cons] at w;omega)]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)

theorem exterior (u : Word) (j : Int) (l : j<start u ∨ -40<j) :
    seed u j=bit (246+j) := by
  rcases l with l|l
  · rw [left u j l];congr 1;omega
  rw [clear u _ l,base,Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.periodic]
  exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)

end Rule30.MovingReel.Gauge
