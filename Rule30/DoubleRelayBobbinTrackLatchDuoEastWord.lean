import Rule30.DoubleRelayBobbinTrackLatchDuoEastPreviewPhase

/-! Four ordinary cells suffice. At a preassigned origin and
orientation test only the raw word 0110. The extra bend predicate
used to propagate packets is unnecessary here. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Preview
open HiddenTile.Ivy.Fifo (Word)
open Quiet.Beam (Down Across)
open Pilot (vertical)
set_option Elab.async false

variable (P v : Word)

def heading (i : Nat) : Int := if vertical (bits P v i) then 1 else -2
def first (i k : Nat) := point P v i k+heading P v i

def word (x : Row) (t : Nat) (a : Int) (vert : Bool) :=
  if vert then Down x t a else Across x t a

def found (i k : Nat) :=
  word (row P v) (stampAt P v i k) (point P v i k) (vertical (bits P v i))

def straight (i k : Nat) (j : Nat) :=
  let t := stampAt P v i k
  let a := first P v i k
  if vertical (bits P v i) then run (row P v) (t+j) a
  else run (row P v) t (a+↑j)

theorem observed (i k : Nat) :
    found P v i k ↔
      [straight P v i k 0,straight P v i k 1,straight P v i k 2,straight P v i k 3]=
      [false,true,true,false] := by
  unfold found word straight first heading
  cases vertical (bits P v i)
  · simp only [Bool.false_eq_true,if_false,Across,List.cons.injEq,and_true]
    have e (x : Int) : x+(-2)+(↑(0:Nat):Int)=x-2 ∧ x+(-2)+(↑(1:Nat):Int)=x-1 ∧
        x+(-2)+(↑(2:Nat):Int)=x ∧ x+(-2)+(↑(3:Nat):Int)=x+1 := by omega
    rw [(e _).1,(e _).2.1,(e _).2.2.1,(e _).2.2.2]
  simp only [if_true,Down,List.cons.injEq,and_true,Nat.add_zero]

theorem from_word {x : Row} {t r : Nat} {a : Int} {b z : Bool} (q : Quiet.Beam x t a b r)
    (l : 2≤r) (g : word x t a z) : b=true := by
  cases z
  · exact q.1.symm.trans (show Across x t a from g).2.2.1
  exact (q.next l).1.symm.trans (show Down x t a from g).2.1

theorem room (i : Nat) : 2*shift P v i+2≤3*i+3 := by
  unfold shift Pilot.skew
  split <;> first | omega | split <;> omega

variable {P v} {H : Prop} {i : Nat}

theorem literal (h : Emitter P v H) (i k : Nat) :
    found P v i k ↔ samples P v true i=true := by
  have u := room P v i
  constructor
  · intro g
    exact from_word ((corridor h i (4*k)).drift (shift P v i) (by omega)) (by omega) g
  intro g
  exact ((all h i k).mpr g).2

theorem raw (h : Emitter P v H) (i k : Nat) :
    [straight P v i k 0,straight P v i k 1,straight P v i k 2,straight P v i k 3]=
      [false,true,true,false] ↔ samples P v true i=true :=
  (observed P v i k).symm.trans (literal h i k)

theorem erased (h : Emitter P v H) (b : samples P v true i=true) (k : Nat) :
    ¬word (invert P v i) (delay P v i (4*k)+shift P v i)
      (point P v i k) (vertical (bits P v i)) := by
  have u := room P v i
  intro g
  have z := from_word ((changed h i (4*k)).drift (shift P v i) (by omega)) (by omega) g
  rw [b] at z
  exact Bool.false_ne_true z

theorem echo {i : Nat} (u : 16≤i) :
    word (row P v) (time P v i+shift P v i) (pin P v i+↑(shift P v i))
      (vertical (bits P v i)) := by
  rw [shift,if_pos u]
  exact (calibration P v u).2

variable (N : Nat → Nat) (wants : ∀i,Fin (N i) → Int)

def readout (P v : Word) (i : Nat) (j : Fin (N i)) :=
  retry P v N (fun n m => wants n m-heading P v n) i j

theorem readout_at (t : Tuned P) (h : Emitter P v H) (i : Nat) (j : Fin (N i)) :
    let k := readout N wants P v i j
    (38+first P v i k+39*↑(stampAt P v i k))%143=(wants i j)%143 ∧
    stampAt P v i k%7=tick P v i%7 ∧
    ([straight P v i k 0,straight P v i k 1,straight P v i k 2,straight P v i k 3]=
      [false,true,true,false] ↔ samples P v true i=true) := by
  refine ⟨?_,residue ..,raw h i _⟩
  have e := aligned N (fun n m => wants n m-heading P v n) t v i j
  unfold phaseAt at e
  dsimp only [first,readout]
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Preview
