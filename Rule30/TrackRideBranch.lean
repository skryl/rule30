import Rule30.TrackRideArray

/-! Raw cells for the first phase-four return. Two Y alternatives
per original letter handle the different widths. The next X tape
uses three alternatives, with the two X0 candidates on distinct
wires. Every pad is an actual zero on the same row. -/
namespace Rule30.TrackRide
open HiddenTile.Ivy.Fifo (Word)
open TrackBrake (clock trim raw watch)
open TrackGraft (code)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def arm (d t i : Nat) : Int :=
  if i=2 then whereAt d 0 2+3-↑t
  else if i=14 then whereAt d 0 3+3-↑t
  else if i=23 then whereAt d 0 3+39-↑t
  else ↑(pivot d)+(if i=34 then 2 else if i=46 then 4 else if i=55 then 0 else -1-↑i : Int)-↑t

def lead (a b : Bool) (i : Nat) :=
  if i=2 then !a else if i=14 then a else if i=23 then a
  else if i=34 then !b else if i=46 then b else if i=55 then b else false

def fork (d t i : Nat) : Int :=
  ↑(pivot d)+(if i=0 then 2 else if i=8 then 10 else if i=17 then 0 else -1-↑i : Int)-↑t

def head (b : Bool) (i : Nat) :=
  if i=0 then !b else if i=8 then b else if i=17 then b else false

def collectY (u : Word) :=
  trim (u.take 12)++trim ((u.drop 12).take 20)++
  trim ((u.drop 32).take 12)++trim (u.drop 44)

def collectX (u : Word) :=
  trim (u.take 8)++trim ((u.drop 8).take 8)++trim (u.drop 16)

def returnY (x : Row) (d t : Nat) :=
  collectY ((List.range 64).map fun i => x (arm d t i))
def returnX (x : Row) (d t : Nat) :=
  collectX ((List.range 24).map fun i => x (fork d t i))

theorem packed (a b : Bool) :
    collectY ((List.range 64).map (lead a b))=[a,b].flatMap (code true) ∧
    collectX ((List.range 24).map (head b))=(out b).flatMap (code false) := by
  cases a <;> cases b <;> exact ⟨rfl,rfl⟩

theorem apart (d t i j : Nat) :
    (arm d t i=arm d t j ↔ i=j) ∧ (fork d t i=fork d t j ↔ i=j) := by
  have e := TrackBrake.positive (d+1)
  have q : whereAt d 0 2>↑(pivot d)+5 := by unfold whereAt east TrackBrake.place;omega
  have g : whereAt d 0 3>whereAt d 0 2 := by
    unfold whereAt TrackBrake.place
    simp only [Nat.mul_zero,Nat.zero_add]
    omega
  constructor
  · refine ⟨?_,by rintro rfl;rfl⟩
    unfold arm
    omega
  refine ⟨?_,by rintro rfl;rfl⟩
  unfold fork
  omega

variable {x : Row} {w : Word} {d k i : Nat} {b : Bool}

theorem pad (h : Line x d b) (l : k≤2*d+4) (i : Nat) (q : i<100) :
    run x (clock k) (↑(pivot d)+(-1-↑i)-↑(clock k))=false := by
  change tap _ _ _ _=_
  rw [h.phase _ _ (by unfold prepare clock;omega) (by omega),
    TrackBrake.digit,if_neg (by omega)]

theorem first_site (l : w.length=2^d*3) (r : Nat) (p : r<12) :
    let t := clock (2*d+3)
    watch (row d w) (whereAt d 0 r) t=(raw (letter w 0) r,false,raw (letter w 0) r) := by
  have g := Nat.two_pow_pos d
  have f : 0≠index d := by unfold index;rw [Nat.pow_succ];omega
  have m : d+1≤TrackBrake.depth (d+1+1) 0 :=
    (TrackBrake.layer _ _ _ (by omega)).mpr ⟨0,by rw [Nat.mul_zero]⟩
  have a := (region (known w 0 (by omega)) f p).observe
    (k:=2*d+3) (by unfold TrackBrake.stop clock;omega)
  rw [TrackBrake.pulse,decide_eq_true (by omega),Bool.and_true,TrackBrake.record,
    TrackBrake.phase,decide_eq_true (by omega),Bool.not_true,Bool.and_false,Bool.and_true] at a
  exact a

theorem Line.contact (h : Line x d b) (l : k≤2*d+4) :
    let p := fun i => run x (clock k) (wire d k i)
    p 2=(!b) ∧ p 4=b ∧ p 0=b ∧ p 10=b := by
  dsimp only [wire]
  have a := h.bit l 4 (by decide)
  have t := h.bit l 10 (by decide)
  rw [tap] at a t
  refine ⟨(h.track l).1,?_,(h.track l).2.1,?_⟩
  · rw [a];cases b <;> cases TrackBrake.phase k <;> decide +kernel
  rw [t];cases b <;> cases TrackBrake.phase k <;> decide +kernel

theorem outputs (l : w.length=2^d*3) :
    let t := clock (2*d+3)
    let r := clock (2*d+4)
    returnY (run (row d w) t) d t=(pair d w).flatMap (code true) ∧
    returnX (run (row d w) r) d r=(out (letter w (index d))).flatMap (code false) := by
  have h := line d w
  have a := first_site l 2 (by decide)
  have b := first_site l 3 (by decide)
  simp only [watch,Prod.mk.injEq] at a b
  have u := h.contact (k:=2*d+3) (by omega)
  have v := h.contact (k:=2*d+4) (by omega)
  have q := packed (letter w 0) (letter w (index d))
  dsimp only
  constructor
  · rw [pair,returnY,←q.1]
    apply congrArg collectY
    apply List.map_congr_left
    intro i p
    rw [arm,lead]
    have g := List.mem_range.mp p
    split
    · rw [a.1];cases letter w 0 <;> rfl
    split
    · rw [b.1];cases letter w 0 <;> rfl
    split
    · rw [b.2.2];cases letter w 0 <;> rfl
    split
    · exact u.1
    split
    · exact u.2.1
    split
    · exact u.2.2.1
    exact pad h (by omega) _ (by omega)
  rw [returnX,←q.2]
  apply congrArg collectX
  apply List.map_congr_left
  intro i p
  have g := List.mem_range.mp p
  rw [fork,head]
  split
  · exact v.1
  split
  · exact v.2.2.2
  split
  · exact v.2.2.1
  exact pad h (by omega) _ (by omega)

end Rule30.TrackRide
