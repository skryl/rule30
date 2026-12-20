import Rule30.TrackSpoolRanks

/-! A local projection for two disjoint banks. An active section is
one complete pair, a cold section one letter. Each section reads its
own physical padding cells. Only entirely vacant sections are dropped. -/
namespace Rule30.TrackSpool.Depth
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Window
set_option Elab.async false
set_option maxRecDepth 3000

def unit (y positive : Bool) := Lanes.text true y (if positive then pair else [false])
def span (y positive : Bool) := if positive then (if y then 48 else 16) else (if y then 12 else 8)

def mark (y positive : Bool) (k : Nat) : Option Nat :=
  if y then
    if k=2 then some 0 else if positive then
      match k with
      | 14 => some 1
      | 23 => some 2
      | 30 => some 3
      | 39 => some 4
      | _ => none
    else none
  else if k=0 then some 0 else if positive && k=9 then some 1 else none

def cell (z : Int) (n : Nat) (y positive : Bool) (i k : Nat) :=
  match mark y positive k with
  | none => zero z n y (if positive then i else n+i) k
  | some r => if positive then bright z n y i r else dark z n y i

def slot (x : Row) (z : Int) (n : Nat) (y positive : Bool) (i : Nat) :=
  trim ((List.range (span y positive)).map fun k => x (cell z n y positive i k))

def tapeAt (x : Row) (z : Int) (n m : Nat) (y : Bool) : Word :=
  (List.range n).flatMap (slot x z n y true) ++
    (List.range m).flatMap (slot x z n y false)

def projected (x : Row) (z : Int) (n m : Nat) (y : Bool) : Config :=
  ⟨Weave.slot (x (phaseAt z n y)),tapeAt x z n m y⟩

structure Shows (x : Row) (z : Int) (n m : Nat) (y b : Bool) : Prop where
  phase : x (phaseAt z n y)=true
  pads : ∀ i<n+m,∀ k<48,x (zero z n y i k)=false
  active : ∀ i<n,∀ r<(if y then 5 else 2),x (bright z n y i r)=b
  cold : ∀ i<m,x (dark z n y i)=(!b)

theorem code (y p lit : Bool) :
    trim ((List.range (span y p)).map (fun k => (mark y p k).isSome && lit))=
      if lit then unit y p else [] := by
  cases y <;> cases p <;> cases lit <;> decide +kernel

theorem bound {y p : Bool} {k r : Nat} (l : k<span y p) (h : mark y p k=some r) :
    r<(if y then 5 else 2) := by
  have t : ∀ y p : Bool,∀ k : Fin (span y p),
      (mark y p k.val).getD 0<(if y then 5 else 2) := by decide +kernel
  have e := t y p ⟨k,l⟩
  rw [h] at e;exact e

variable {x : Row} {z : Int} {n m i : Nat} {y b : Bool}

theorem readSlot (h : Shows x z n m y b) (p : Bool) (l : i<(if p then n else m)) :
    slot x z n y p i=if (if p then b else !b) then unit y p else [] := by
  rw [slot,←code]
  apply congrArg trim
  apply List.map_congr_left
  intro k hk
  have a := List.mem_range.mp hk
  rw [cell]
  cases q : mark y p k with
  | none =>
    cases p <;> simp only [Bool.false_eq_true,↓reduceIte] at l ⊢ <;>
      exact h.pads _ (by omega) _ (by unfold span at a;split at a <;> split at a <;> omega)
  | some r =>
    cases p
    · exact h.cold _ l
    exact h.active _ l _ (bound a q)

theorem repeatBank (f : Nat → Word) (w : Word) (j : Nat) (h : ∀ i<j,f i=w) :
    (List.range j).flatMap f=many w j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.range_succ,List.flatMap_append,ih (fun i l => h i (by omega)),
      List.flatMap_cons,List.flatMap_nil,List.append_nil,h j (by omega),suffix]

theorem noBits (n : Nat) : many [] n=[] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [many,ih];rfl

theorem tiles (n : Nat) (y p : Bool) :
    many (unit y p) n=Lanes.text true y (if p then letters n else Choice.zeros n) := by
  induction n with
  | zero => cases p <;> cases y <;> rfl
  | succ n ih =>
    have e : (if p then letters (n+1) else Choice.zeros (n+1))=
        (if p then pair else [false])++(if p then letters n else Choice.zeros n) := by
      cases p <;> rfl
    rw [many,e,Lanes.text_append,ih];rfl

theorem projection (h : Shows x z n m y b) :
    projected x z n m y=
      (⟨Weave.slot true,Lanes.text true y (if b then letters n else Choice.zeros m)⟩ : Config) := by
  have a (i : Nat) (l : i<n) :
      slot x z n y true i=if b then unit y true else [] := readSlot h true l
  have d (i : Nat) (l : i<m) :
      slot x z n y false i=if !b then unit y false else [] := readSlot h false l
  rw [projected,tapeAt,h.phase,repeatBank _ _ n a,repeatBank _ _ m d]
  cases b <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,↓reduceIte,
    noBits,List.append_nil,List.nil_append,tiles]

theorem ordinary (z : Int) (b : Bool) (n m : Nat) (a : m≤2*n) (y : Bool) :
    Shows (Front.row z b (boundary n y)) z n m y b :=
  ⟨cursor z b n y,fun _ _ _ _ => cleared _ _ _ _ _ _,
    fun _ l _ r => (Front.copies z b (brightFits l r)).1,
    fun _ l => (Front.copies z b (darkFits (Nat.lt_of_lt_of_le l a))).2⟩

end Rule30.TrackSpool.Depth
