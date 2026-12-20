import Rule30.GridRevisitPhaseXorAlarm

/-!
Each operand is a raw cell on the unedited orbit. The neighboring
raw cell holds the complement of the running parity. Changing any
one operand in place reverses the final all-time detector outcome.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Xor
open HiddenFollow.Phase (distance)
open HiddenTile.Register (detector)
open HiddenTile.Restart (Past base)
open HiddenTile.Relay (put)

def limit (D n : Nat) := base (HiddenTile.Turn.extent (Dock.size D) 78)-4*↑(steps n)
def install (d : Bool) : List Bool → Row
  | [] => row d false []
  | x::u => row d x u
def count (d : Bool) (u : List Bool) := u.foldl (· ^^ ·) d
def time (u : List Bool) := 1776*u.length
def site (u v : List Bool) := port (steps (u.length+v.length)) v.length+834

theorem lower (D n : Nat) : limit D n<port D n-1553 := by
  unfold limit port steps base Dock.port HiddenTile.Turn.origin HiddenTile.Turn.port
    HiddenTile.Buffer.center
  omega

theorem stripe (D : Nat) (u : List Bool) : Past (west D u) (limit D u.length) := by
  induction u with
  | nil =>
    have w : Past (Dock.terminal D) (base (HiddenTile.Turn.extent (Dock.size D) 78)) :=
      HiddenTile.Turn.west (Dock.size D) [Dock.invert]
    have l : base (HiddenTile.Turn.extent (Dock.size D) 78)≤Dock.port D := by
      unfold base Dock.port HiddenTile.Turn.origin HiddenTile.Turn.port HiddenTile.Buffer.center
      omega
    have e := w.underneath l (Dock.tone 1288) 5836
    intro i hi
    have v : i<port D 0-↑(distance (Fold.program true [])) := by
      rw [show distance (Fold.program true [])=6930 by decide]
      unfold limit steps port base Dock.port HiddenTile.Turn.origin HiddenTile.Turn.port
        HiddenTile.Buffer.center at *
      omega
    rw [west,HiddenFollow.Phase.untouched _ _ _ _ _ (.inl v)]
    exact e i hi
  | cons x u ih =>
    let j := port D (u.length+1)
    have e : Past (model D false x u) (limit D u.length) := by
      intro i l
      have h := lower D u.length
      rw [(loaded D false x u).2 i (by omega)]
      exact ih i l
    have l : limit D u.length≤j+223 := by
      have := lower D u.length
      unfold j port at *
      omega
    have w := e.underneath l tone 1776
    intro i hi
    have h := lower D (u.length+1)
    rw [List.length_cons] at hi
    rw [west]
    dsimp only
    rw [if_pos (by omega)]
    exact w i (by unfold limit steps at *;omega)

set_option exponentiation.threshold 1000 in
theorem exterior (d x : Bool) (u : List Bool) :
    let D := steps u.length
    Past (row d x u) (limit D u.length) ∧
    ∀i,port D u.length+893≤i → row d x u i=false := by
  dsimp only
  constructor
  · intro i hi
    have := lower (steps u.length) u.length
    rw [row,(loaded _ d x u).2 _ (by omega)]
    exact stripe _ _ i hi
  intro i hi
  rw [row,model,layout,if_neg (by omega),patch,HiddenTile.Cascade.change_bit,if_neg (by omega)]
  have h : middle d%2^893=middle d := Nat.mod_eq_of_lt (by cases d <;> decide +kernel)
  rw [←h,Nat.testBit_mod_two_pow,decide_eq_false (by omega),Bool.false_and]

variable {z : Row} {D : Nat} {d x y : Bool} {u v : List Bool}

theorem Loaded.through (u : List Bool) (h : Loaded z D d x (u++y::v)) :
    Loaded (run z (1776*(u.length+1))) D (count (d ^^ x) u) y v := by
  induction u generalizing z d x with
  | nil => exact h.next
  | cons b u ih =>
    rw [List.cons_append] at h
    rw [List.length_cons,show 1776*(u.length+1+1)=1776+1776*(u.length+1) by omega,run_add]
    exact ih h.next

variable (d : Bool) (u : List Bool) (x : Bool) (v : List Bool)

theorem here :
    Loaded (run (install d (u++x::v)) (time u)) (steps (u.length+v.length)) (count d u) x v := by
  cases u with
  | nil =>
    rw [List.nil_append,List.length_nil,Nat.zero_add,show time []=0 by rfl,run]
    exact loaded _ _ _ _
  | cons b u =>
    have e := (loaded (steps (u++x::v).length) d b (u++x::v)).through u
    rw [List.cons_append,install,row,time,List.length_cons,
      show u.length+1+v.length=(u++x::v).length by rw [List.length_append,List.length_cons];omega]
    exact e

theorem read :
    let z := install d (u++x::v)
    let t := time u
    let i := site u v
    run z t i=x ∧ run z t (i+1)=(!count d u) ∧
      run z (t+1123) (i-386)=(count d u ^^ x) := by
  have e := here d u x v
  dsimp only
  rw [run_add,site,show port (steps (u.length+v.length)) v.length+834+1=
      port (steps (u.length+v.length)) v.length+835 by omega,
    show port (steps (u.length+v.length)) v.length+834-386=
      port (steps (u.length+v.length)) v.length+448 by omega]
  exact ⟨e.1.raw.1,e.1.raw.2,e.read⟩

theorem alarm :
    detector.eventually (install d u) ↔ count d u=true := by
  cases u with
  | nil => simp [install,signal,parity,count]
  | cons x u => exact signal d x u

def flip := put (run (install d (u++x::v)) (time u)) (site u v) (!x)

theorem opposite (b : Bool) (w : List Bool) : count (!b) w=(!count b w) := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih =>
    change count ((!b) ^^ a) w=(!count (b ^^ a) w)
    rw [show ((!b) ^^ a)=(!(b ^^ a)) by cases a <;> cases b <;> decide,ih]

theorem diagnostic (s : Nat) :
    detector.fires (run (flip d u x v) s) ↔ s+time u=date (u.length+v.length) ∧
      count d (u++x::v)=false := by
  have e := (here d u x v).write (!x)
  have t : steps v.length+time u=steps (u.length+v.length) := by unfold steps time;omega
  have w : parity (count d u) (!x) v=(!count d (u++x::v)) := by
    rw [parity,show (count d u ^^ !x)=(!(count d u ^^ x)) by cases count d u <;> cases x <;> decide]
    change count (!(count d u ^^ x)) v=_
    rw [opposite]
    unfold count
    rw [List.foldl_append]
    rfl
  rw [flip,site,e.detect t,w]
  simp [date]

theorem reversed :
    detector.eventually (flip d u x v) ↔ ¬detector.eventually (install d (u++x::v)) := by
  rw [alarm]
  constructor
  · rintro ⟨s,h⟩
    rw [((diagnostic _ _ _ _ s).mp h).2]
    decide
  intro h
  have e : count d (u++x::v)=false := by cases g : count d (u++x::v) <;> simp_all
  have a : time u≤date (u.length+v.length) := by
    unfold time date Dock.date HiddenTile.Turn.report steps
    omega
  exact ⟨date (u.length+v.length)-time u,(diagnostic _ _ _ _ _).mpr ⟨by omega,e⟩⟩

end Rule30.Grid.Revisit.PhaseCounter.Xor
