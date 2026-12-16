import Rule30.DoubleRelayBobbinTrackPostFlashAgeRead
import Rule30.CompassQueueFlareRetryRun

/-! Read two literal inputs and distinguish each of two later causal
changes by a stable register, even if the receiver misses the entire
source computation. The physical station index is not a parameter
of the readout. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Age
open Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false

/-- The receiver can wait at the origin. On any wake, it starts the
periodic walk with only the current phase and one register. -/
def Response (x : Row) (d : Nat) (z : Data) :=
  (∀ cut,(∃t,cut≤t ∧ awake x t) ↔ z≠none) ∧
  ∀t,awake x t → ∀r j,t<j → (read (path x t) (stamp (d+t)) r j).2=z

variable {n d L : Nat} {x : Row}

theorem active (a : Armed x (site n)) (e : first x (L+2)) (d : Nat) :
    Response x d (some (stamp (d+L))) :=
  ⟨fun cut => (wake a cut).trans ⟨fun _ => by simp,fun _ => e.rings⟩,
    fun _ h r _ u => settle a e h d r (by omega)⟩

theorem inactive (a : Armed x (site n)) (e : ¬rings x) (d : Nat) :
    Response x d none := by
  constructor
  · intro cut
    rw [wake a cut]
    simp [e]
  intro t h
  exact False.elim (e ((wake a t).mp ⟨t,Nat.le_refl _,h⟩))

/-- All timestamps and labels are indexed by the start of the vertical
pair, two ticks before the original spatial alarm. -/
def answer (a b : Bool) : Data :=
  if a then some (if b then 8 else 10) else if b then some 3 else none

theorem ordinary (n : Nat) (a b : Bool) :
    Response (Retry.board n a b) 0 (answer a b) := by
  cases a <;> cases b
  · exact inactive (Retry.ready n _ _) (Retry.negative n) _
  · have w := Retry.later n
    rw [show 4451+26*n=4449+26*n+2 by omega] at w
    have g := active (Retry.ready n _ _) w 0
    rw [show stamp (0+(4449+26*n))=3 by apply Fin.ext; change _%13=3; omega] at g
    exact g
  · have w := (Retry.earlier n).1
    rw [show 194+26*n=192+26*n+2 by omega] at w
    have g := active (Retry.ready n _ _) w 0
    rw [show stamp (0+(192+26*n))=10 by apply Fin.ext; change _%13=10; omega] at g
    exact g
  have w := (Retry.earlier n).2
  rw [show 205+26*n=203+26*n+2 by omega] at w
  have g := active (Retry.ready n _ _) w 0
  rw [show stamp (0+(203+26*n))=8 by apply Fin.ext; change _%13=8; omega] at g
  exact g

theorem literal (n : Nat) (a b : Bool) :
    Response ((Retry.code n).row (Retry.input a b)) 0 (answer a b) := by
  rw [Retry.placed]
  exact ordinary _ _ _

theorem injective : ∀ a b c f,answer a b=answer c f ↔ a=c ∧ b=f := by decide

theorem changed (n : Nat) :
    Response (Copy.flip (Retry.board n true true) (site n+32)) 0 (some 3) := by
  rw [Retry.retry]
  exact ordinary n false true

private theorem after {k m i r b : Nat}
    (g : Rounds.waits (Rounds.testFlip i r b k) m (Retry.fuel false true)=true)
    (u : i+r=11) (v : r+4≤b) :
    Armed (run (Copy.flip (run (Retry.board n false true) (11*m+i)) (site n+↑b)) r)
      (site n) := by
  obtain ⟨z,h,a,y,_⟩ := Rounds.through (Retry.ready n false true) (Retry.top n _ _) g
  rw [Rounds.testFlip,Bool.and_eq_true,beq_iff_eq] at h
  rw [run_add]
  exact Rounds.rearmFlip a y h.1 u v

private theorem advance {x : Row} {i k : Nat} (g : first x (i+k)) :
    first (run x i) k := by
  refine ⟨by rw [←run_add]; exact g.1,?_⟩
  intro j h
  rw [←run_add]
  exact g.2 _ (by omega)

def writer (n : Nat) :=
  Copy.flip (run (Retry.board n false true) 6) (site n+27)

theorem writing (n : Nat) : Response (run (writer n) 5) 11 (some 0) := by
  have a : Armed (run (writer n) 5) (site n) :=
    after (i:=6) (r:=5) (b:=27) (m:=0) (k:=32) (by decide +kernel) (by decide) (by decide)
  have w := Retry.middleEdit n
  rw [show 386+26*n=5+(379+26*n+2) by omega] at w
  have g := active a (advance w) 11
  rw [show stamp (11+(379+26*n))=0 by apply Fin.ext; change _%13=0; omega] at g
  exact g

theorem generated (n : Nat) : Response (run (Retry.edit n) 2) 792 (some 2) := by
  have a : Armed (run (Retry.edit n) 2) (site n) :=
    after (i:=9) (r:=2) (b:=804) (m:=71) (k:=337) Retry.changed (by decide) (by decide)
  have w := Retry.delayed n
  rw [show 3738+26*n=2+(3734+26*n+2) by omega] at w
  have g := active a (advance w) 792
  rw [show stamp (792+(3734+26*n))=2 by apply Fin.ext; change _%13=2; omega] at g
  exact g

/-- The two generated branch diagnostics affect distinct stable outputs.
The first site is high and the generated candidate is physically low. -/
theorem causal (n : Nat) :
    let x := Retry.board n false true
    run x 6 (site n+27)=true ∧ run x 790 (Retry.pin n)=false ∧
    Response x 0 (some 3) ∧
    Response (run (Copy.flip (run x 6) (site n+27)) 5) 11 (some 0) ∧
    Response (run (Copy.flip (run x 790) (Retry.pin n)) 2) 792 (some 2) :=
  ⟨(Retry.sender n true).2.2,(Retry.actual n).2.2.1,ordinary n false true,
    writing n,generated n⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Age
