import Rule30.QuickStopShelfSource

/-! Finite data on an ultimately periodic west and a zero east.
Each input symbol occupies a literal site. The eastern one
terminates the list of pairs and serves as a second header. -/
namespace Rule30.Quick.Stop.Free.Port.Shelf
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Fast (Top)

def word (h : Head) := 0x1014b19f9b ||| (h.a.toNat <<< 33) |||
  (h.b.toNat <<< 30) ||| (h.c.toNat <<< 27)
def strip := 0xcf6a2e21a5a8e
def load (h : Head) := strip ||| (word h <<< 53)
def template (h : Head) := seedRow (load h)
def endAt (s : Tape) : Int := 4096+↑(pad s.u).length
def start (s : Tape) : Row := fun i =>
  if i<4096 then template s.h i else
  if i=endAt s then true else ((pad s.u)[(i-4096).toNat]?).getD false

def code : Encoding where
  left := Port.code.left
  right := Port.code.right
  start _ := -4
  data w := List.ofFn fun i : Fin (4101+(pad (take w).u).length) =>
    start (take w) (-4+↑i.val)

def sites : List Int := [87,86,84,83,81]
def read (x : Row) (n : Nat) : Tape :=
  take (sites.map x ++ List.ofFn fun j : Fin n => x (4096+↑j.val))

variable (h : Head) (s : Tape)

theorem small : word h<2^37 := by
  cases h with
  | mk a b c => cases a <;> cases b <;> cases c <;> decide

theorem initTemplate : Primed (template h) := by
  apply init
  cases h with
  | mk a b c => cases a <;> cases b <;> cases c <;> decide

theorem upper : Top (template h) 54 (word h) := by
  intro i
  rw [show (54:Int)+↑i=1+↑(53+i:Nat) by omega,template,seedRow,Decade.east,load,
    Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
    Nat.add_sub_cancel_left,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : strip<2^53)
      (Nat.pow_le_pow_right (by decide) (by omega))),Bool.false_or]

theorem right : Flare.Prefix.End (template h) 90 := by
  constructor
  · have v : template h 90=(word h).testBit 36 := upper h 36
    rw [v]
    cases h with
    | mk a b c => cases a <;> cases b <;> cases c <;> decide
  intro i hi
  rw [show i=54+↑(i-54).toNat by omega,upper h (i-54).toNat]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (small h)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem same {i : Int} (l : i<4096) : start s i=template s.h i := by rw [start,if_pos l]

theorem ready : Primed (start s) := by
  constructor
  · intro j
    rw [same s (by omega),(initTemplate _).1]
  rw [←(initTemplate s.h).2]
  apply Twenty.equal_mod
  intro i l
  rw [low_bit _ (by omega),low_bit _ (by omega),move,move,same s (by omega)]

theorem east {n : Nat} (l : n<4096) : Upper (start s) n (load s.h) := by
  intro i hi
  rw [same _ (by omega)]
  exact Port.east _ n _ hi

theorem endRow : Flare.Prefix.End (start s) (endAt s) := by
  unfold endAt
  constructor
  · rw [start,if_neg (by omega),endAt,if_pos rfl]
  intro i hi
  rw [start,if_neg (by omega),endAt,if_neg (by omega),List.getElem?_eq_none (by omega)]
  rfl

theorem outer : Top (start s) (endAt s) 1 := by
  intro i
  cases i
  · rw [Int.natCast_zero,Int.add_zero,(endRow s).1]
    rfl
  rw [(endRow s).2 _ (by omega),Nat.testBit_lt_two_pow
    (Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self)]

theorem encoded (w : Word) : code.row w=start (take w) := by
  funext i
  rw [Encoding.row]
  by_cases lo : i< -4
  · rw [if_pos (show i<code.start w from lo)]
    let j := (-4-i-1).toNat
    have h : code.left.read (code.start w-i-1).toNat=background j := by
      simp only [code,Port.code,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
      exact read_mod j
    rw [h,show i= -↑(j+5:Nat) by unfold j;omega,(ready _).1]
    rfl
  rw [if_neg (show ¬i<code.start w from lo)]
  have l : (code.data w).length=4101+(pad (take w).u).length := by rw [code,List.length_ofFn]
  have r : code.start w= -4 := rfl
  dsimp only
  split
  · simp only [code,List.get_eq_getElem,List.getElem_ofFn]
    rw [show -4+↑(i-(-4)).toNat=i by omega]
  next h =>
    rw [l,r] at h
    rw [(endRow _).2 _ (by unfold endAt;omega)]
    exact (show ∀ j,(⟨[false],by decide⟩ : Period).read j=false by intro k;simp [Period.read]) _

theorem literal : sites.map (start s)=lead s.h := by
  have g : sites.map (template s.h)=lead s.h := by
    cases s.h with
    | mk a b c => cases a <;> cases b <;> cases c <;> decide +kernel
  rw [←g]
  apply List.map_congr_left
  intro i hi
  apply same
  simp [sites] at hi
  omega

theorem value {j : Nat} (l : j<(pad s.u).length) :
    start s (4096+↑j)=(pad s.u)[j] := by
  rw [start,if_neg (by omega),endAt,if_neg (by omega),
    show ((4096:Int)+↑j-4096).toNat=j by omega,List.getElem?_eq_getElem l];rfl

theorem initial : read (start s) (pad s.u).length=s := by
  have g : (List.ofFn fun j : Fin (pad s.u).length =>
      start s (4096+↑j.val))=pad s.u := by
    apply List.ext_getElem (by rw [List.length_ofFn])
    intro i hi hv
    rw [List.getElem_ofFn,value s hv]
  rw [read,literal,g]
  exact back s

theorem decoded (r : Int) (h : Flare.Prefix.End (start s) r) :
    read (start s) (r-4096).toNat=s := by
  rw [(endRow s).unique h |>.symm,endAt,show ((4096:Int)+↑(pad s.u).length-4096).toNat=
    (pad s.u).length by omega,initial]

end Rule30.Quick.Stop.Free.Port.Shelf
