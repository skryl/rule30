import Rule30.BobbinLogicTailPrimeCore

/-!
The board is a twelve-cell seed followed by the raw field words.
A placement theorem isolates a whole word from both neighbors,
including earlier words with equal total width.
-/
namespace Rule30.Complexity.Actions

open RingScan
open ForwardLoom.Bobbin.Relay Shadow.Control
open Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def field : Gate → List Tile
  | .X => X
  | .Y => Y

def fields : List Gate → List Tile
  | [] => []
  | g::w => field g ++ fields w

def layout (w : List Gate) (s : Tape) := tape (fields w) s

def seed (w : List Gate) := Rec.concat (2884:Nat).testBit 12 (layout w (fun _ => false))

def board (w : List Gate) : Row := RingScan.row (seed w)

theorem field_width (g : Gate) : span (field g)=size g := by cases g <;> rfl

theorem fields_width (w : List Gate) : span (fields w)=width w := by
  induction w with
  | nil => rfl
  | cons g w ih => rw [fields,span_append,field_width,ih,width]

theorem fields_append (a b : List Gate) : fields (a++b)=fields a++fields b := by
  induction a with
  | nil => rfl
  | cons g a ih => rw [List.cons_append,fields,ih,fields,List.append_assoc]

theorem layout_append (a b : List Gate) (s : Tape) :
    layout (a++b) s=layout a (layout b s) := by
  rw [layout,fields_append,tape_append];rfl

theorem layout_tail (w : List Gate) (s : Tape) :
    drop (layout w s) (width w)=s := by
  rw [layout,←fields_width,tail]

theorem seed_tail (a b : List Gate) :
    drop (seed (a++b)) (12+width a)=layout b (fun _ => false) := by
  rw [seed,Rec.split,Rec.tail,layout_append,layout_tail]

theorem outside (w : List Gate) (z : Int) (h : z ≤ -↑(12+width w:Nat) ∨ 0<z) :
    board w z=false := by
  rw [board,RingScan.row]
  split
  · rfl
  have d := congrFun (seed_tail w []) ((-z).toNat-(12+width w))
  rw [List.append_nil,drop,show 12+width w+((-z).toNat-(12+width w))=(-z).toNat by omega] at d
  exact d

theorem fixed (w : List Gate) (z : Int) (h : -12<z) :
    board w z=board [] z := by
  rw [board,board,RingScan.row,RingScan.row]
  split
  · rfl
  rw [seed,seed,Rec.concat,Rec.concat,if_pos (by omega),if_pos (by omega)]

theorem board_local (a a' u b b' : List Gate) (h : width a=width a')
    (z : Int) (l : -↑(12+width a+width u:Nat)<z) (r : z≤ -↑(12+width a:Nat)) :
    board (a++u++b) z=board (a'++u++b') z := by
  let j := (-z).toNat - (12+width a)
  have e := congrFun (seed_tail a (u++b)) j
  have e' := congrFun (seed_tail a' (u++b')) j
  rw [drop,show 12+width a+j=(-z).toNat by unfold j;omega,layout_append] at e
  rw [drop,show 12+width a'+j=(-z).toNat by unfold j;omega,layout_append] at e'
  rw [board,board,RingScan.row,RingScan.row,if_neg (by omega),if_neg (by omega),
    List.append_assoc,List.append_assoc,e,e']
  exact early (fields u) _ _ _ (by rw [fields_width];unfold j;omega)

end Rule30.Complexity.Actions
