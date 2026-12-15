import Rule30.CompassBellCrestTempoFieldDuoEdit

/-! The two source bits are literal and independent. A single
fixed patch is extended by two alternating cells per tail zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Duo
open Pulse (Word)
open Rule30.HiddenTile.Difference.Pivot.Five.Stock (flip)

def edge := low+7
def stopAt (n : Nat) := edge+122+2*↑n
def rail (n : Nat) (i : Int) :=
  decide (edge+2≤i ∧ i≤stopAt n ∧ (i-edge)%2=0)
def board (a b : Bool) (n : Nat) : Row := fun i =>
  if i<place 20 then wire 20 i
  else if i<edge then (bits a b).testBit (i-place 20).toNat
  else rail n i

theorem indices :
    place 20=16818 ∧ low=16830 ∧ high=16835 ∧ edge=16837 ∧
      firstCell=16805 ∧ secondCell=16800 := by decide

theorem tailBits (a b : Bool) :
    ∀i : Fin 142,19≤i.val →
      (bits a b).testBit i.val=decide (21≤i.val ∧ (i.val-19)%2=0) := by
  cases a <;> cases b <;> decide +kernel

theorem prepared (a b : Bool) (n : Nat) : System (board a b n) a b := by
  constructor
  · intro i hi
    rw [board,if_pos hi]
  intro i hi
  rw [board,if_neg (by omega)]
  split
  · rw [show (place 20+↑i-place 20).toNat=i by omega]
  rename_i l
  unfold edge low at l
  unfold width at hi
  rw [tailBits a b ⟨i,hi⟩ (by change 19≤i;omega),rail]
  dsimp only
  unfold stopAt edge low
  congr 1
  apply propext
  omega

theorem base (a b : Bool) (n : Nat) : Base (board a b n) (site 0) 47 :=
  lower (prepared a b n).opens.1

theorem swap (a b : Bool) (n : Nat) :
    flip (board a b n) high=board (!a) b n ∧ flip (board a b n) low=board a (!b) n := by
  obtain ⟨h,l⟩ := (prepared a b n).switch
  have z (x : Row) (c d : Bool) (u : System x c d)
      (v : ∀i≥edge,x i=rail n i) : x=board c d n := by
    funext i
    rw [board]
    split
    · exact u.1 i (by assumption)
    split
    · have f := u.2 (i-place 20).toNat (by unfold width;unfold edge low at *;omega)
      rwa [show place 20+↑(i-place 20).toNat=i by omega] at f
    exact v _ (by omega)
  constructor
  · apply z _ _ _ h
    intro i hi
    rw [Rule30.HiddenTile.Difference.Pivot.Five.Stock.flip,if_neg
      (by unfold edge low at hi;unfold high;omega),board,
      if_neg (by unfold edge low at hi;omega),if_neg (by omega)]
  apply z _ _ _ l
  intro i hi
  rw [Rule30.HiddenTile.Difference.Pivot.Five.Stock.flip,if_neg
    (by unfold edge at hi;omega),board,if_neg (by unfold edge low at hi;omega),if_neg (by omega)]

def code : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start _ := site 0
  data w :=
    List.ofFn fun i : Fin (16951+2*(w.length-2)) =>
      board (w[0]?.getD false) (w[1]?.getD false) (w.length-2) (site 0+↑i.val)

theorem extent (w : Word) : (code.data w).length=16951+2*(w.length-2) := List.length_ofFn

theorem encoded (a b : Bool) (w : Word) :
    code.row (a::b::w)=board a b w.length := by
  funext i
  rw [Encoding.row]
  simp only [code,List.length_cons,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.getD_some,show w.length+1+1-2=w.length by omega]
  split
  · rename_i h
    rw [base _ _ _ _ h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact Flare.same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show site 0+↑(i-site 0).toNat=i by omega,show w.length+1+1-2=w.length by omega]
  rename_i h
  rw [List.length_ofFn] at h
  have z := indices
  have l : site 0=9 := by decide
  rw [board,if_neg (by omega),if_neg (by omega),rail,decide_eq_false (by unfold stopAt;omega)]
  simp [Watched.code,Period.read]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Duo
