import Rule30.DoubleRelayBobbinScriptForkSlots

/-! At the binary Track level the entire change is two nine-bit translations of the same substitution payload. Both ordinary cyclic-tag inputs have equal length. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Fork
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def slot (side grow : Bool) := (if side then 28 else 16) + (if grow then 0 else 9)

def stamp (side grow : Bool) : Word := Track.frame payload (slot side grow) 65536

theorem block (side grow : Bool) :
    alphabet.block machine payload (.cell false (edit side grow))=stamp side grow := by
  rw [Track.Alphabet.block,Script.base]
  cases side <;> cases grow <;> rfl

theorem displacement (side : Bool) :
    slot side false=slot side true+9 ∧
    (stamp side false).length=(stamp side true).length := by
  refine ⟨by cases side <;> rfl,?_⟩
  rw [stamp,stamp,Track.frame_length,Track.frame_length] <;> cases side <;> decide

def packet (a : Letter) := alphabet.block machine payload (.cell false a)

def before (x y : Nat) := alphabet.block machine payload (.cell true head) ++
  (pre false x y).flatMap packet

def between (x y : Nat) := (join x y).flatMap packet

def after := (post true).flatMap packet ++ alphabet.block machine payload .last

theorem translated (grow : Bool) (x y : Nat) :
    word (table grow) (start x y)=
      before x y ++ stamp false grow ++ between x y ++ stamp true grow ++ after := by
  rw [word,Track.Alphabet.input,paired,Track.mark,Track.Alphabet.raw,Track.Alphabet.tape]
  simp only [before,between,after,List.map_append,List.map_cons,List.cons_append,
    List.flatMap_cons,List.flatMap_append,List.flatMap_nil,List.append_nil,
    List.flatMap_map,Function.comp_def,List.append_assoc]
  rw [← block,← block]
  rfl

theorem literal (grow : Bool) (x y : Nat) :
    input (table grow) (start x y)=
      Weave.input (before x y) ++ Weave.input (stamp false grow) ++
      Weave.input (between x y) ++ Weave.input (stamp true grow) ++ Weave.input after := by
  rw [input,translated]
  simp only [Weave.input,List.flatMap_append]

theorem same_length (x y : Nat) :
    (input (table false) (start x y)).length=(input (table true) (start x y)).length := by
  rw [input,input,Weave.length,Weave.length,translated,translated]
  simp only [List.length_append,(displacement true).2,(displacement false).2]

theorem pair (x y : Nat) :
    report (board (table false) (start x y)) ∧ ¬report (board (table true) (start x y)) := by
  simp [moving]

end Rule30.DoubleRelay.Bobbin.Script.Fork
