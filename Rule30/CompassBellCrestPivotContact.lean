import Rule30.CompassBellCrestPivotProbe

namespace Rule30.HiddenTile.Difference.Pivot
open Ruler (frame)
open Turn (Present)
open Pace (seam body Piece)

def Ready (x : Row) (a b : Bool) := West x ∧ Strip x (-64) 50 (pad a b)

def Signal (x : Row) (s : Bool) :=
  if s then Strip x (-14) 78 (body Piece.middle 0) else seam.On x (-14)

def change (x : Row) (l r f : Bool) : Row := fun i =>
  x i ^^ (if i= -28 then l else if i= -21 then r else if i= -9 then f else false)

theorem same (x : Row) : change x false false false=x := by
  funext i;simp [change]

variable {x : Row} {a b s : Bool} {k n v : Nat}

theorem start (h : Ready x a b) (p : Strip x (-14) k v) :
    Present x (-64) 0 (50+k,2^50*v+pad a b) := by
  rw [Present,Ruler.origin]
  exact Pace.join (l:=50) h.2 p (small _ _)

theorem wired : ∀a b l r,∀i : Fin 50,
    ((pad a b).testBit i.val ^^ (if i.val=36 then l else if i.val=43 then r else false))=
      (pad (a ^^ l) (b ^^ r)).testBit i.val := by decide +kernel

theorem changed (h : Ready x a b) (l r f : Bool) :
    Ready (change x l r f) (a ^^ l) (b ^^ r) := by
  constructor
  · intro i hi
    rw [change,if_neg (by omega),if_neg (by omega),if_neg (by omega),Bool.xor_false,h.1 _ hi]
  intro i hi
  simp only [change,h.2 _ hi,if_neg (show (-64:Int)+↑i≠ -9 by omega),
    show ((-64:Int)+↑i= -28)=(i=36) by apply propext;omega,
    show ((-64:Int)+↑i= -21)=(i=43) by apply propext;omega]
  exact wired a b l r ⟨i,hi⟩

theorem shift (p : Strip x (-14) k v) (l r f : Bool) :
    Strip (change x l r f) (-14) k (v ^^^ (32*f.toNat)) := by
  intro i hi
  rw [change,p _ hi,if_neg (by omega),if_neg (by omega),Nat.testBit_xor]
  cases f with
  | false => simp
  | true =>
    rw [show 32*Bool.toNat true=2^5 by decide,Nat.testBit_two_pow]
    split
    · rw [decide_eq_true (by omega)]
    rw [decide_eq_false (by omega)]

theorem control (h : Ready x a b) (p : Signal x s) (l r f : Bool) :
    Outcome (change x l r f) 0 (answer (a ^^ l) (b ^^ r) (s ^^ f))
      (due (a ^^ l) (b ^^ r) s f) := by
  have c := changed h l r f
  cases s with
  | false =>
    obtain ⟨i,hi,g⟩ := p
    apply probe_sound c.1 (start c (shift g l r f))
    · rw [Nat.zero_add];exact bound _ _ _ _
    exact on_time _ _ _ ⟨i,hi⟩
  | true =>
    apply probe_sound c.1 (start c (shift p l r f))
    · rw [Nat.zero_add];exact bound _ _ _ _
    exact idle _ _ _

theorem read : ∀a b,(pad a b).testBit 36=(!a) ∧ (pad a b).testBit 43=b :=
  by decide +kernel

theorem source (h : Ready x a b) (l : Signal x s) :
    x (-28)=(!a) ∧ x (-21)=b ∧ x (-9)=s := by
  obtain ⟨f,g⟩ := read a b
  refine ⟨(h.2 36 (by decide)).trans f,(h.2 43 (by decide)).trans g,?_⟩
  cases s with
  | false =>
    obtain ⟨i,hi,z⟩ := l
    have r : ∀i : Fin seam.count,5<seam.width i.val ∧
        (seam.value i.val).testBit 5=false := by decide +kernel
    obtain ⟨t,e⟩ := r ⟨i,hi⟩
    exact (z 5 t).trans e
  | true => exact (l 5 (by decide)).trans (by decide +kernel)

end Rule30.HiddenTile.Difference.Pivot
