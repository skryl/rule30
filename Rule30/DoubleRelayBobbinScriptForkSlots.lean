import Rule30.DoubleRelayBobbinScriptForkRun

/-! Only one encoded slot in each script copy is changed. The two positions and all other cells are independent of the chosen program. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Fork
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def first : Word :=
  [true,false,true,false,true,true,true,true,false,false,true]

def last : Word :=
  [true,true,true,true,true,false,true,true,true,false,true,false]

theorem script (grow : Bool) :
    Track.Script.encode (tape (table grow))=first++(!grow)::last := by
  cases grow <;> decide +kernel

abbrev Letter := Deck.Cell PC

def edit (side grow : Bool) : Letter := .plain .seek (.bit side (!grow) (!grow))

theorem different (side : Bool) : edit side false≠edit side true := by simp [edit]

def head : Letter := .plain .seek (.reg (some .X))

def regs (x y : Nat) := List.replicate (2^x-1) (Deck.Item.reg (some .X)) ++
  Deck.digits .Y y ++ Deck.digits .Z 3

def pre (side : Bool) (x y : Nat) :=
  (regs x y ++ Deck.slots side first).map (Deck.Cell.plain PC.seek)

def post (side : Bool) := (Deck.slots side last).map (Deck.Cell.plain PC.seek)

theorem bank (side grow : Bool) (x y : Nat) :
    (Deck.bank side (initial (table grow) (start x y))).map (Deck.Cell.plain PC.seek)=
      head::(pre side x y++edit side grow::post side) := by
  change ((Deck.digits .X x ++ Deck.digits .Y y ++ Deck.digits .Z 3 ++
    Deck.slots side (Track.Script.encode (tape (table grow)))).map _)=_
  have h : Deck.digits .X x=Deck.Item.reg (some .X)::
      List.replicate (2^x-1) (.reg (some .X)) := by
    have a : 0<2^x := Nat.pow_pos (by decide)
    rw [← List.replicate_succ,Nat.sub_add_cancel a]
    rfl
  rw [script,h]
  simp only [pre,post,regs,Deck.slots,head,edit,List.cons_append,List.map_cons,
    List.map_append,List.append_assoc]

def join (x y : Nat) :=
  post false ++ Deck.Cell.seam PC.seek :: head :: pre true x y

theorem paired (grow : Bool) (x y : Nat) :
    cells (table grow) (start x y) =
      head :: (pre false x y ++ edit false grow :: (join x y ++ edit true grow :: post true)) := by
  change (Deck.bank false (initial (table grow) (start x y))).map (Deck.Cell.plain PC.seek) ++
    Deck.Cell.seam PC.seek ::
      (Deck.bank true (initial (table grow) (start x y))).map (Deck.Cell.plain PC.seek)=_
  rw [bank,bank]
  simp only [join,List.cons_append,List.append_assoc]

theorem positions (x y : Nat) :
    (pre false x y).length+1=2^x+2^y+19 ∧
    (join x y).length+1=2^x+2^y+33 := by
  have : 0<2^x := Nat.pow_pos (by decide)
  simp only [pre,join,post,regs,Deck.slots,Deck.digits,List.length_map,List.length_append,
    List.length_replicate,List.length_cons,show first.length=11 from rfl,show last.length=12 from rfl]
  omega

end Rule30.DoubleRelay.Bobbin.Script.Fork
