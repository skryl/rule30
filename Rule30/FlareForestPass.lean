import Rule30.Simulation

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest
open CTS (Program Config next halted initial)
set_option Elab.async false

abbrev Word := List Bool
abbrev Phase (p : Program) := Fin p.size
abbrev Mask (p : Program) := Phase p → Bool

/-- Every appendant occupies a whole number of phase cycles. -/
def Aligned (p : Program) := ∀ i, (p.rules i).length%p.size=0

def phase (p : Program) (a : Nat) : Phase p := ⟨a%p.size,Nat.mod_lt _ p.positive⟩
def start (p : Program) (a : Nat) (w : Word) : Config p := ⟨phase p a,w⟩
def rows (p : Program) (a : Nat) (w : Word) (t : Nat) :=
  iterateSource next (start p a w) t

def emit (p : Program) (a : Nat) : Word → Word
  | [] => []
  | b::w => (if b then p.rules (phase p a) else []) ++ emit p (a+1) w

def sees (p : Program) (a : Nat) (f : Mask p) : Word → Bool
  | [] => false
  | b::w => (b && f (phase p a)) || sees p (a+1) f w

variable {p : Program} {a e t u : Nat} {f g : Mask p} {w : Word}

theorem zero (p : Program) (w : Word) : start p 0 w=initial p w := by
  simp [start,phase,initial]

theorem compose (c : Config p) (m n : Nat) :
    iterateSource next c (m+n)=iterateSource next (iterateSource next c m) n := by
  induction m generalizing c with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih => rw [Nat.succ_add,iterateSource,iterateSource,ih]

theorem pop (p : Program) (a : Nat) (b : Bool) (w : Word) :
    next (start p a (b::w))=
      start p (a+1) (w ++ if b then p.rules (phase p a) else []) := by
  have k : (a%p.size+1)%p.size=(a+1)%p.size := Nat.mod_add_mod _ _ _
  cases b <;> simp [start,phase,next,k]

/-- Exact tape after consuming any prefix, including all writes. -/
theorem segment (p : Program) (a : Nat) (w v : Word) :
    rows p a (w++v) w.length=start p (a+w.length) (v++emit p a w) := by
  induction w generalizing a v with
  | nil => simp [rows,iterateSource,emit]
  | cons b w ih =>
    rw [List.cons_append,List.length_cons,rows,iterateSource,pop,List.append_assoc]
    rw [←rows,ih,emit,List.append_assoc,show a+1+w.length=a+(w.length+1) by omega]

theorem pass (p : Program) (a : Nat) (w : Word) :
    rows p a w w.length=start p (a+w.length) (emit p a w) := by
  simpa using segment p a w []

theorem prior (p : Program) (a : Nat) (h : t<w.length) :
    ¬halted (rows p a w t) := by
  have z := segment p a (w.take t) (w.drop t)
  rw [List.take_append_drop,List.length_take,Nat.min_eq_left (by omega)] at z
  rw [z,halted,start]
  simp [Nat.not_le_of_gt h]

theorem thenRows (p : Program) (a : Nat) (w : Word) (t : Nat) :
    rows p a w (w.length+t)=rows p (a+w.length) (emit p a w) t := by
  rw [rows,compose,←rows,pass];rfl

theorem onGrid (h : Aligned p) (a : Nat) (w : Word) :
    (emit p a w).length%p.size=0 := by
  induction w generalizing a with
  | nil => simp [emit]
  | cons b w ih =>
    cases b
    · simpa [emit] using ih (a+1)
    rw [emit,if_pos rfl,List.length_append,Nat.add_mod,h,ih]
    simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest
