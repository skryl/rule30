import Rule30.ForwardLoomDrumEdit

/-! A literal initial row. The bridge reads a and b separately. The
payload is written once at constant pitch. Both half-lines are fixed
periodic tails relative to the ends of the finite patch. -/
namespace Rule30.ForwardLoom.Drum
open HiddenTile Weave

def size (n : Nat) := 5919+52542*n

def board (a b : Bool) (w : List Bool) : Row := fun i =>
  if i<gate w.length then stock 90 92 i
  else if i<edge w.length then lower (track w) 13 (edge w.length-1-i).toNat
  else if i<edge w.length+651 then (jack a b).testBit (i-edge w.length).toNat
  else stock (edge w.length+651) 4 i

theorem cold_of_range {x : Row} {j : Int} {bs : List Block} {p : Nat}
    (h : ∀ i, j-↑(width bs)≤i → i<j → x i=lower bs p (j-1-i).toNat) :
    Cold x j p bs := by
  induction bs generalizing j p with
  | nil => trivial
  | cons b bs ih =>
    rw [Cold]
    simp only [width] at h
    constructor
    · intro i hi
      rw [h _ (by omega) (by omega),lower,if_pos (by omega)]
      congr 1;omega
    apply ih
    intro i hi v
    rw [h _ (by omega) (by omega),lower,if_neg (by omega)]
    congr 1;omega

theorem mounted (a b : Bool) (w : List Bool) : Mounted (board a b w) a b w := by
  have v : gate w.length≤edge w.length := by unfold gate edge;omega
  constructor
  · constructor
    · intro i hi
      rw [board,if_neg (by omega),if_neg (by omega),if_pos (by omega),
        show (edge w.length+↑i-edge w.length).toNat=i by omega]
    apply east
    intro i hi
    rw [board,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  · apply cold_of_range
    intro i hi u
    rw [(geometry b w).1] at hi
    rw [board,if_neg (by omega),if_pos u]
  intro i hi
  rw [board,if_pos hi]
  exact congrFun (stock_at w 0).symm i

theorem isolated (a b : Bool) (w : List Bool) :
    board a (!b) w=flip (board a b w) (edge w.length+301) := by
  have v : gate w.length≤edge w.length := by unfold gate edge;omega
  funext i
  by_cases e : i=edge w.length+301
  · subst i
    simp only [board,flip,ite_true,if_neg (show ¬edge w.length+301<gate w.length by omega),
      if_neg (show ¬edge w.length+301<edge w.length by omega),
      if_pos (show edge w.length+301<edge w.length+651 by omega),socket,
      if_pos (show (edge w.length+301-edge w.length).toNat=301 by omega)]
  simp only [flip,if_neg e,board,socket,if_neg (show ¬(i-edge w.length).toNat=301 by omega)]

structure Input where
  a : Bool
  b : Bool
  payload : List Bool

def west : Period :=
  ⟨List.ofFn fun i : Fin 47634 => stock 90 92 (-1-↑i.val), by rw [List.length_ofFn];decide⟩

def eastSide : Period :=
  ⟨List.ofFn fun i : Fin 47634 => stock 0 4 (↑i.val), by rw [List.length_ofFn];decide⟩

def encoding (parse : List Bool → Input) : Encoding where
  left := west
  right := eastSide
  start _ := 0
  data u :=
    let z := parse u
    List.ofFn fun i : Fin (size z.payload.length) => board z.a z.b z.payload i.val

theorem encoded (parse : List Bool → Input) (u : List Bool) :
    (encoding parse).row u=board (parse u).a (parse u).b (parse u).payload := by
  let w := (parse u).payload
  have l : 0<gate w.length := by unfold gate;omega
  have v : gate w.length≤edge w.length := by unfold gate edge;omega
  have e : (↑(size w.length):Int)=edge w.length+651 := by unfold size edge;omega
  funext i
  simp only [Encoding.row,encoding,List.length_ofFn]
  by_cases h : i<0
  · rw [if_pos h,board,if_pos (show i<gate w.length by omega)]
    simp only [west,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,stock]
    rw [show (-1-↑((0-i-1).toNat%47634)-90)%1401=(i-90)%1401 by omega]
    rw [show (↑(92:Nat)+(-1-↑((0-i-1).toNat%47634))-90-(i-90)%1401-27)%34=
      (↑(92:Nat)+i-90-(i-90)%1401-27)%34 by omega]
  rw [if_neg h]
  by_cases f : (i-0).toNat<size w.length
  · rw [dif_pos f,List.get_eq_getElem,List.getElem_ofFn,
      show (↑(i-0).toNat:Int)=i by omega]
  rw [dif_neg f,board,if_neg (show ¬i<gate w.length by omega),
    if_neg (show ¬i<edge w.length by omega),if_neg (show ¬i<edge w.length+651 by omega)]
  change eastSide.read ((i-0).toNat-size w.length)=stock (edge w.length+651) 4 i
  simp only [eastSide,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,stock]
  rw [show (↑(((i-0).toNat-size w.length)%47634)-0)%1401=(i-(edge w.length+651))%1401 by omega]
  rw [show (↑(4:Nat)+↑(((i-0).toNat-size w.length)%47634)-0-(i-(edge w.length+651))%1401-27)%34=
    (↑(4:Nat)+i-(edge w.length+651)-(i-(edge w.length+651))%1401-27)%34 by omega]

end Rule30.ForwardLoom.Drum
