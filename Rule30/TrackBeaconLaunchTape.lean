import Rule30.TrackBeaconLaunchFirst

/-!
After tick 37 the active source repeats a fixed pair, doubling at
every return. Each scheduled logical bit occupies its own site. A
separate raw occupancy bit and phase bit work even in the single-edit
comparison. The number of reserved slots is still supplied externally.
-/
namespace Rule30.TrackBeaconLaunch
open TrackBeaconGrowth (Trial select active)
open RingScan
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open TrackSpool (table block many)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def address (n : Nat) (y v : Bool) := 28*n+if v then 86 else if y then 84 else 73

theorem pair (c : Trial) (n : Nat) (y v : Bool) :
    (if y then bank c else push (bank c)) (address n y v)=(v && active c) := by
  have a : ∀ (c : Trial) (y v : Bool),
      (if y then bank c else push (bank c)) (address 0 y v)=(v && active c) := by decide +kernel
  rw [← a c y v,show address n y v=address 0 y v+28*n by unfold address;omega]
  cases y
  · exact (repeats c 1).multiple _ _ (by cases v <;> decide)
  exact (repeats c 0).multiple _ _ (by cases v <;> decide)

def span (n : Nat) := 96+1344*n
def width (n : Nat) (y : Bool) := if y then span (n*2) else span n
def time (n : Nat) (y : Bool) := 7+date (width n y) (lag y)

theorem dates (n : Nat) (h : 0<n) :
    37<time n false ∧ time n false<time n true ∧ time n true+1=time (n*2) false := by
  have lt := (wait dark (span n) (span (n*2)) 11 0 (by unfold span;omega)
    (by unfold span;omega) (by unfold span;omega)).1
  have ge := Nat.lt_two_pow_self (n:=span n)
  have f : 96≤span n := by unfold span;omega
  simp only [time,width,lag,Bool.false_eq_true,↓reduceIte]
  unfold date at *
  omega

def start (i : Nat) (y : Bool) :=
  if y then 48*i else 48*(i/2)+14+16*(i%2)
def pins (y : Bool) : List Nat :=
  (block y).zipIdx |>.map fun u => address u.2 y u.1
def slot (i : Nat) (y : Bool) (j : Nat) := j+28*start i y
def pitch (y : Bool) := if y then 1344 else 448

theorem layout (y : Bool) :
    (pins y).Pairwise (·<·) ∧
    (∀ j∈pins y, 64≤j ∧ j<64+pitch y) ∧
    (pins y).length=(if y then 48 else 16) := by
  cases y <;> decide +kernel

theorem ordered (y : Bool) (i i' j j' : Nat) (h : j∈pins y) (l : j'∈pins y)
    (p : i<i' ∨ (i=i' ∧ j<j')) : slot i y j<slot i' y j' := by
  have a := (layout y).2.1 j h
  have b := (layout y).2.1 j' l
  unfold slot start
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
    unfold slot address width span start
    cases y <;> cases v <;> simp only [Bool.false_eq_true,↓reduceIte] at m ⊢ <;> omega)]
  rw [show slot i y (address j y v)=address (j+start i y) y v by
    unfold slot address; omega]
  exact pair _ _ _ _

def raw (c : Trial) (n : Nat) (y : Bool) :=
  (List.range n).flatMap (group c n y)

theorem live_raw (c : Trial) (n : Nat) (y : Bool) (h : active c=true) :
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

def occupied (c : Trial) (n : Nat) (y : Bool) := sample c y (width n y) 58
def cursor (c : Trial) (n : Nat) (y : Bool) := sample c y (width n y) (if y then 14 else 19)

theorem flags (c : Trial) (n : Nat) (y : Bool) :
    occupied c n y=active c ∧ cursor c n y=phase c := by
  rw [occupied,cursor,physical _ _ _ _ (by unfold width span;split <;> omega)
    (by unfold width span;split <;> omega),physical _ _ _ _
    (by unfold width span;split <;> omega) (by unfold width span;split <;> omega)]
  clear n
  revert c y
  decide +kernel

def view (c : Trial) (n : Nat) (y : Bool) : State :=
  ⟨Weave.slot (cursor c n y),if occupied c n y then raw c n y else []⟩

theorem observed_config (c : Trial) (k : Nat) (y : Bool) :
    view c (2^(k+1)) y=result (left c) (right c) k y := by
  have e : (left c && right c)=active c := by revert c;decide
  rw [view,(flags ..).1,(flags ..).2,result,phase,e]
  cases h : active c
  · rfl
  rw [live_raw _ _ _ h]

theorem actual (a b : Bool) (n : Nat) (y : Bool) (i : Nat) :
    sample (select a b) y (width n y) i =
    run (code.row [a,b]) (time n y) (13+↑(time n y)-↑i) := by
  rw [sample,(real _ _).1,install,time,run_add]
  congr 1
  omega

end Rule30.TrackBeaconLaunch
