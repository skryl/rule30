import Rule30.TrackRideCost

/-! Positions of the literal X and Y cells during every phase-zero
round. A slot disappears exactly when all its sampled cells are zero.
The central lane uses the same relative sites at launch and throughout
the phase-zero prefix. -/
namespace Rule30.TrackRide
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open TrackBrake (clock fuse trim raw depth watch)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def offset (r : Nat) : Int := if r=2 then 2 else if r=3 then 0 else -1-↑r
def cell (d t i r : Nat) :=
  if i=index d then ↑(pivot d)+offset r-↑t
  else if t=0 then whereAt d i r else whereAt d i r+3-↑t
def positions (y : Bool) :=
  if y then List.range 12 else (List.range 8).map (fun r => r+2)
def scan (x : Row) (d t i : Nat) (y : Bool) := (positions y).map fun r => x (cell d t i r)
def board (x : Row) (d t n : Nat) (y : Bool) :=
  fuse (fun i => trim (scan x d t i y)) n
def input (x : Row) (d n : Nat) := fuse (fun i => scan x d 0 i false) n

variable {x : Row} {d t k i r : Nat} {w : Word} {a b : Bool}

theorem standardized (y a : Bool) :
    (positions y).Nodup ∧
    (∀r∈positions y,r<12) ∧
    (positions y).map (raw a)=(if y then TrackKiln.Y a else TrackKiln.X a) ∧
    trim ((positions y).map (raw a))=(positions y).map (raw a) ∧
    trim ((positions y).map (fun _ => false))=[] := by
  cases y <;> cases a <;> decide +kernel

theorem ctrl_bit (h : Line x d b) (r : Nat) (u : r<12) :
    x (cell d 0 (index d) r)=raw b r := by
  rw [cell,if_pos rfl,Int.natCast_zero,Int.sub_zero,h _ (by unfold offset;split <;> first | omega | (split <;> omega)),
    lane_east _ _ _ (by unfold prepare offset;split <;> first | omega | (split <;> omega))]
  exact (show ∀j : Fin 12,TrackBrake.digit (initial b) (offset j.val)=raw b j.val by
    cases b <;> decide +kernel) ⟨r,u⟩

theorem ctrl_pass (h : Line x d b) (l : k≤2*d+4) (r : Nat) (u : r<12) :
    run x (clock k) (cell d (clock k) (index d) r)=raw b r := by
  rw [cell,if_pos rfl]
  change tap _ _ _ _=_
  rw [h.phase k _ (by unfold offset prepare clock;split <;> first | omega | (split <;> omega))
    (by unfold offset;split <;> first | omega | (split <;> omega))]
  exact (show ∀j : Fin 12,TrackBrake.digit (pulse b (TrackBrake.phase k)) (offset j.val)=
      raw b j.val by cases b <;> cases TrackBrake.phase k <;> decide +kernel) ⟨r,u⟩

theorem regular (e : w[i]?=some a) (v : i≠index d) (l : k≤2*d+4) (q : r<12) :
    run (row d w) (clock k) (cell d (clock k) i r)=
      (raw a r && decide (k≤2*depth (d+1+1) i+1)) := by
  rw [cell,if_neg v,if_neg (by unfold clock;omega)]
  exact (congrArg Prod.fst ((region e v q).observe (k:=k) (by unfold TrackBrake.stop clock;omega)))

theorem selected (d : Nat) : d+1≤depth (d+1+1) (index d) :=
  (TrackBrake.layer _ _ _ (by omega)).mpr ⟨1,by rw [Nat.mul_one];rfl⟩

theorem occupied (d : Nat) (e : w[i]?=some a) (l : k≤2*d+3) (q : r<12) :
    run (row d w) (clock k) (cell d (clock k) i r)=
      (raw a r && decide (k≤2*depth (d+1+1) i+1)) := by
  by_cases v : i=index d
  · subst i
    rw [ctrl_pass (line _ _) (by omega) r q,letter,e,Option.getD_some,
      decide_eq_true (by have := selected d;omega),Bool.and_true]
  exact regular e v (by omega) q

theorem literal (w : Word) (d : Nat) :
    input (row d w) d w.length=(source w).tape := by
  change fuse _ _=w.flatMap TrackKiln.X
  apply TrackBrake.direct
  intro i a e
  rw [scan,←show _=TrackKiln.X a from (standardized false a).2.2.1]
  apply List.map_congr_left
  intro r p
  have q := (standardized false a).2.1 _ p
  by_cases v : i=index d
  · subst i
    rw [ctrl_bit (line _ _) _ q,letter,e,Option.getD_some]
  rw [cell,if_neg v,if_pos rfl,regular_input e v q]

theorem array (w : Word) (l : k≤d+1) (y : Bool) :
    let t := clock (2*k+y.toNat)
    board (run (row d w) t) d t w.length y=
      (TrackBrake.thin w k).flatMap (if y then TrackKiln.Y else TrackKiln.X) := by
  apply TrackBrake.collect _ _ _ (d+1+1) _ (by omega)
  intro i a e
  have h := standardized y a
  have u : 2*k+y.toNat≤2*d+3 := by cases y <;> simp <;> omega
  have s (r : Nat) (p : r∈positions y) :=
    occupied d e u (h.2.1 r p)
  rw [scan,List.map_congr_left s]
  simp only [
    show 2*k+y.toNat≤2*depth (d+1+1) i+1 ↔ k≤depth (d+1+1) i by
      cases y <;> simp <;> omega]
  split
  · rename_i g
    simp only [decide_eq_true g,Bool.and_true,h.2.2.2.1]
    rw [h.2.2.1]
    cases y <;> rfl
  rename_i g
  simp only [decide_eq_false g,Bool.and_false,h.2.2.2.2]

end Rule30.TrackRide
