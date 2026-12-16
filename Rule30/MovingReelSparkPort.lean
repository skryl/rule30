import Rule30.MovingReelSparkSource

/-!
Start with no comparison and no stationary marker. Every high
contributes one identical probe at its own input index. The first
probe writes a marker that stays available to all later probes.
-/
namespace Rule30.MovingReel.Spark
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (detector fires)
open Rotor.Front.Pair.Compass.Queue.Flare (first lit)
open Cancel.Feedback
open Cascade (Ready Stamp Low Spaced gap layout splice reference pull)

def key (n : Nat) := 13*n+3
def clock (n : Nat) := visit 0 (key n)
def done (n : Nat) := finish 0 (key n)
def slots : Nat → Word → List Nat
  | _, [] => []
  | n, false::u => slots (n+1) u
  | n, true::u => key n::slots (n+1) u
def seed (u : Word) := layout 0 0 (slots 0 u)

structure Port (z : Row) (s n : Nat) (u : Word) (a : Bool) : Prop where
  room : s+45≤clock n
  dark : ∀t<s,¬lit (run z t)
  field : if a then Ready 0 s (slots n u) (run z s) else run z s=layout 0 s (slots n u)

theorem dates (n : Nat) : clock n=457+143*n ∧ done n=clock n+11 := by
  unfold clock done finish visit key Cancel.base
  constructor <;> omega

theorem more (n : Nat) : done n+45≤clock (n+1) := by
  rw [(dates n).2,(dates n).1,(dates (n+1)).1];omega

theorem armed (n : Nat) : send (phase (key n))=true := by
  have h : phase (key n)=phase 3 := by apply Fin.ext;dsimp [phase,key];omega
  rw [h];decide +kernel

variable {z : Row} {s n i t : Nat} {u v : Word} {a : Bool} {j : Int}

theorem spaced (l : s+45≤clock n) (u : Word) : Spaced 0 s (slots n u) := by
  induction u generalizing n s with
  | nil => trivial
  | cons b u ih =>
    cases b
    · rw [slots]
      exact ih (by rw [(dates n).1] at l;rw [(dates (n+1)).1];omega)
    exact ⟨l,ih (more n)⟩

theorem start (u : Word) : Port (seed u) 0 0 u false :=
  ⟨by rw [(dates 0).1];omega,fun _ h => False.elim (by omega),rfl⟩

theorem Port.skip (a0 : Port z s n (false::u) a) : Port z s (n+1) u a := by
  have h := a0.room
  rw [(dates n).1] at h
  exact ⟨by rw [(dates (n+1)).1];omega,a0.dark,a0.field⟩

theorem Port.openField (a0 : Port z s n u false) : run z s=layout 0 s (slots n u) := a0.field
theorem Port.ready (a0 : Port z s n u true) : Ready 0 s (slots n u) (run z s) := a0.field

theorem Port.low (h : Port z s n (true::u) false) (l : s≤t) (e : t≤done n)
    (g : -40-↑(done n)+↑t<j) : run z t j=run (feed 0 (key n)) t j := by
  have b : s≤visit 0 (key n) := Nat.le_trans (Nat.le_add_right _ _) h.room
  have r := (pull (reference 0 s (key n)) (gap 0 s (key n))
    (layout 0 (done n) (slots (n+1) u))).2 (t-s) (by unfold gap;unfold done at e;omega) j
      (by unfold gap;unfold done at *;omega)
  rw [reference,←run_add,Nat.add_sub_of_le l] at r
  rw [←Nat.add_sub_of_le l,run_add,h.openField,slots,layout]
  exact r.trans (by rw [Nat.add_sub_of_le l])

theorem Port.installed (h : Port z s n (true::u) false) :
    run z (done n)=splice (reference 0 s (key n)) (gap 0 s (key n))
      (layout 0 (done n) (slots (n+1) u)) := by
  have b : s≤visit 0 (key n) := Nat.le_trans (Nat.le_add_right _ _) h.room
  have r := (pull (reference 0 s (key n)) (gap 0 s (key n))
    (layout 0 (done n) (slots (n+1) u))).1
  change run (layout 0 s (slots n (true::u))) (gap 0 s (key n))=_ at r
  rw [←h.openField,←run_add,Cascade.gap_end b] at r
  exact r

theorem Port.write (h : Port z s n (true::u) false) :
    Port z (done n) (n+1) u true := by
  have b : s≤visit 0 (key n) := Nat.le_trans (Nat.le_add_right _ _) h.room
  refine ⟨more n,?_,?_⟩
  · intro t e
    by_cases q : t<s
    · exact h.dark _ q
    have f (k : Int) (a : -2≤k) := h.low (j:=k) (by omega) (Nat.le_of_lt e) (by omega)
    rw [lit,f _ (by decide),f _ (by decide),f _ (by decide),f _ (by decide)]
    exact darkBefore _ _ (Nat.le_of_lt e)
  change Ready _ _ _ _
  rw [h.installed]
  constructor
  · intro i l
    rw [splice]
    split
    · rfl
    rw [Cascade.reference_under b l,Cascade.clear_seam (spaced (more n) u) (by omega)]
    rfl
  rw [Stamp,Center.words_equal (y:=target (send (phase (key n)))) (b:=6)
    (fun i _=> by rw [splice,if_neg (by omega),Cascade.reference_end b]),
    show done n%11=6 by unfold done finish visit key Cancel.base;omega,armed]
  decide +kernel

theorem Port.exit (h : Port z s n (true::u) true) : first z (477+143*n) := by
  have b : s≤visit 0 (key n) := Nat.le_trans (Nat.le_add_right _ _) h.room
  have r : Ready 0 s (key n::slots (n+1) u) (run z s) := h.ready
  rw [show 477+143*n=s+(visit 0 (key n)-s+20) by unfold visit key Cancel.base at *;omega]
  exact first.shift (r.hot b (armed n)) h.dark

end Rule30.MovingReel.Spark
