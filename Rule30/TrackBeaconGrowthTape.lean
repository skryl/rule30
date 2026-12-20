import Rule30.TrackBeaconGrowthRays
import Rule30.TrackSpoolTape

/-!
Independent of the two input literals or of the diagnostic edit, read
one cell per bit in order. At the growing dates the same cells are all
zero on the three halting inputs and on the single-edit comparison.
The number of slots belongs to the observation, not the alarm.
-/
namespace Rule30.TrackBeaconGrowth
open RingScan
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open TrackSpool (table block many)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def address (n : Nat) (y v : Bool) := 48+14*n+if y then (if v then 11 else 7)
  else (if v then 12 else 9)

theorem pair (c : Trial) (n : Nat) (y v : Bool) :
    (if y then bank c else push (bank c)) (address n y v)=(v && active c) := by
  have a : ∀ (c : Trial) (y v : Bool),
      (if y then bank c else push (bank c)) (address 0 y v)=(v && active c) := by decide +kernel
  rw [← a c y v]
  cases y
  · change steps (bank c) 1 (address n false v)=steps (bank c) 1 (address 0 false v)
    rw [show address n false v=address 0 false v+14*n by unfold address;omega]
    exact (repeats c 1).multiple _ _ (by cases v <;> decide)
  change bank c (address n true v)=bank c (address 0 true v)
  rw [show address n true v=address 0 true v+14*n by unfold address;omega]
  exact (repeats c 0).multiple _ _ (by cases v <;> decide)

def span (n : Nat) := 64+672*n
def width (n : Nat) (y : Bool) := if y then span (n*2) else span n
def time (n : Nat) (y : Bool) := 2+date (width n y) (lag y)

theorem dates (n : Nat) (h : 0<n) :
    time n false<time n true ∧ time n true+1=time (n*2) false := by
  have lt := (wait dark (span n) (span (n*2)) 4 0 (by unfold span;omega)
    (by unfold span;omega) (by unfold span;omega)).1
  have ge := Nat.lt_two_pow_self (n:=span (n*2))
  have f : 5≤span (n*2) := by unfold span;omega
  simp only [time,width,lag,Bool.false_eq_true,↓reduceIte]
  unfold date at *
  omega

def pins (y : Bool) : List Nat :=
  (block y).zipIdx |>.map fun u => address u.2 y u.1

def pitch (y : Bool) := if y then 672 else 224
def slot (i : Nat) (y : Bool) (j : Nat) := j+pitch y*i

theorem layout (y : Bool) :
    (pins y).Pairwise (·<·) ∧
    (∀ j∈pins y, 48≤j ∧ j<48+pitch y) ∧
    (pins y).length=(if y then 48 else 16) := by
  cases y <;> decide +kernel

theorem ordered (y : Bool) (i i' j j' : Nat) (h : j∈pins y) (l : j'∈pins y)
    (p : i<i' ∨ (i=i' ∧ j<j')) : slot i y j<slot i' y j' := by
  have a := (layout y).2.1 j h
  have b := (layout y).2.1 j' l
  unfold slot
  cases y <;> simp only [pitch, Bool.false_eq_true, ↓reduceIte] at * <;> omega

def group (c : Trial) (n : Nat) (y : Bool) (i : Nat) :=
  (pins y).map fun j => sample c y (width n y) (slot i y j)

theorem group_eq (c : Trial) (n i : Nat) (y : Bool) (l : i<n) :
    group c n y i=(block y).map (fun v => v && active c) := by
  have arr : (block y)=((block y).zipIdx).map Prod.fst := by cases y <;> rfl
  have bnd : ∀ u∈(block y).zipIdx, u.2<(if y then 48 else 16) := by
    cases y <;> decide +kernel
  rw [group,pins,List.map_map]
  conv => rhs; rw [arr,List.map_map]
  refine List.map_congr_left ?_
  rintro ⟨v,j⟩ h
  have m := bnd _ h
  dsimp only [Function.comp_apply] at m ⊢
  rw [physical _ _ _ _ (by unfold width span;split <;> omega) (by
    unfold slot address width span pitch
    cases y <;> cases v <;> simp only [Bool.false_eq_true,↓reduceIte] at m ⊢ <;> omega)]
  rw [show slot i y (address j y v)=address (j+(if y then 48 else 16)*i) y v by
    unfold slot address pitch
    cases y <;> cases v <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega]
  exact pair _ _ _ _

def raw (c : Trial) (n : Nat) (y : Bool) :=
  (List.range n).flatMap (group c n y)

theorem live (c : Trial) (n : Nat) (y : Bool) (h : active c=true) :
    raw c n y=many (block y) n := by
  apply TrackSpool.project
  intro i l
  rw [group_eq _ _ _ _ l,h]
  simp

theorem blank_all (c : Trial) (n : Nat) (y : Bool) (h : active c=false) :
    ∀ b∈raw c n y,b=false := by
  intro b e
  obtain ⟨i,k,u⟩ := List.mem_flatMap.mp e
  rw [group_eq _ _ _ _ (List.mem_range.mp k),h] at u
  obtain ⟨v,_,b⟩ := List.mem_map.mp u
  exact b.symm.trans (by simp)

def phase (c : Trial) (n : Nat) (y : Bool) :=
  sample c y (width n y) (address 0 y true)

theorem flag (c : Trial) (n : Nat) (y : Bool) :
    phase c n y=board c 4 := by
  rw [phase,physical _ _ _ _ (by unfold width span;split <;> omega)
    (by cases y <;> simp [address,width,span] <;> omega),pair,gate_bit,Bool.true_and]

def view (c : Trial) (n : Nat) (y : Bool) : CTS.Config (Weave.program table) :=
  let w := raw c n y
  ⟨Weave.slot (phase c n y),if w.contains true then w else []⟩

theorem observed_config (c : Trial) (n : Nat) (y : Bool) (l : 0<n) :
    view c n y=⟨Weave.slot (active c),if active c then many (block y) n else []⟩ := by
  simp only [view,flag,gate_bit]
  cases h : active c
  · have a : (raw c n y).contains true=false := by
      apply Bool.eq_false_iff.mpr
      intro t
      exact absurd (blank_all _ _ _ h true (List.contains_iff_mem.mp t)) (by decide)
    rw [a]; rfl
  have a : true∈many (block y) n := by
    cases n with
    | zero => omega
    | succ n =>
      rw [many]
      exact List.mem_append_left _ (show true∈block y by cases y <;> decide)
  rw [live _ _ _ h,List.contains_iff_mem.mpr a]

end Rule30.TrackBeaconGrowth
