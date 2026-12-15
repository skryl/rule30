import Rule30.CompassQueueFlareFocusSchedule
import Rule30.CompassQueueFlareCoupleBound
import Rule30.CompassQueueFlareKeyPrepare

/-! Translating a loaded clock preserves its raw program, source
age and taps, with the same translation on every moving row.
A Flare key can be translated east by a multiple of thirteen
without moving the fixed detector at sites −2 through 1. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dock
open Fast (Clock)
open Ruler (frame)
open CTS (Program)
open Pulse (Word)

variable (r : Int) (x : Row) (q : Clock)

def east : Row := fun i => x (i-r)

theorem ordinary (t : Nat) :
    run (east r x) t=east r (run x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    rw [run,ih,Rule30.step,east,east,east,east,run,Rule30.step,
      show i-1-r=i-r-1 by omega,show i+1-r=i-r+1 by omega]

theorem moving (t : Nat) :
    frame (east r x) t=east r (frame x t) := by
  funext i
  rw [frame,ordinary,east,east,frame,show i+↑t-r=i-r+↑t by omega]

def translate : Clock where
  x := east r q.x
  d := q.d+r
  P := q.P
  E := q.E
  B := q.B
  H := by
    intro i l
    rw [moving,east,east,q.H _ (by omega)]
  L j := by
    rw [moving,east,east,show q.d+r-↑(q.B j)-r=q.d-↑(q.B j) by omega]
    exact q.L j

theorem row (n : Nat) :
    (translate r q).row n=east r (q.row n) := moving ..

theorem tap (j : Nat) : (translate r q).tap j=q.tap j+r := by
  have h := (translate r q).change j
  have f := q.change j
  change Rightmost ((translate r q).row (2^j)) (east r q.x) _ at h
  rw [row] at h
  rcases Int.lt_trichotomy ((translate r q).tap j) (q.tap j+r) with l|e|l
  · have a := h.2 _ l
    rw [east,east,Int.add_sub_cancel] at a
    exact False.elim (f.1 a)
  · exact e
  exact False.elim (h.1 (f.2 _ (by omega)))

theorem loaded {p : Program} (h : q.Loaded p) : (translate r q).Loaded p := by
  apply Eq.trans _ h
  unfold Clock.table
  congr 1
  funext i
  dsimp only [translate]
  rw [moving,east]
  congr 1
  omega

def offset (l : Nat) : Int := 13*↑l
def extra (l : Nat) := east (offset l) x

theorem opened {n : Nat} {b : Bool} (h : Key.Open x n b) (l : Nat) :
    Key.Open (extra x l) (n+l) b := by
  have e : Key.address (n+l)=Key.address n+offset l := by
    unfold Key.address gate offset
    omega
  constructor
  · intro i hi
    rw [extra,east,h.1 _ (by omega)]
    congr 1
    omega
  rw [←h.2]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases a : i<17
  · rw [Center.word_bit _ _ a,Center.word_bit _ _ a,extra,east,e]
    congr 1
    omega
  have g := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt a)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) g),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) g)]

theorem begins (h : Base x (site 0) 47) (l : Nat) : Key.begins (extra x l) := by
  refine ⟨47+(2-offset l-site 0),?_⟩
  intro i hi
  rw [extra,east,h _ (by unfold offset site;omega)]
  congr 1
  omega

def shift (e : Encoding) (d : Word → Nat) : Encoding where
  left := e.left
  right := e.right
  start w := e.start w+offset (d w)
  data := e.data

theorem encoded (e : Encoding) (d : Word → Nat) (w : Word) :
    (shift e d).row w=extra (e.row w) (d w) := by
  funext i
  rw [Encoding.row,extra,east,Encoding.row]
  dsimp only [shift]
  rw [show i-(e.start w+offset (d w))=i-offset (d w)-e.start w by omega]
  by_cases p : i<e.start w+offset (d w)
  · rw [if_pos p,if_pos (show i-offset (d w)<e.start w by omega),
      show e.start w+offset (d w)-i=e.start w-(i-offset (d w)) by omega]
  rw [if_neg p,if_neg (show ¬i-offset (d w)<e.start w by omega)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dock
