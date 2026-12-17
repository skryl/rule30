import Rule30.HiddenSparkSwitch

/-!
One effective finite input convention with two common periodic
tails and one literal detector. The first two letters select the
inputs. Each remaining letter occupies one 78-cell group.
-/
namespace Rule30.HiddenSpark
open HiddenTile HiddenTile.Relay

def load : List Bool → Int
  | _::_::w => -68*↑w.length
  | _ => 0

def payload : List Bool → List Bool
  | a::b::w => List.ofFn fun k : Fin (156+78*w.length) =>
      seed (stream w) a b (↑k.val-78*↑w.length)
  | _ => []

def encoder : Encoding where
  left := (code false).left
  right := (code false).right
  start := load
  data := payload

def detector : Detector where
  start := 2
  pattern := List.ofFn fun i : Fin 7 => (51:Nat).testBit i.val
  nonempty := by decide

theorem measured (x : Row) : detector.fires x ↔ hit x := by
  simp only [Detector.fires,detector,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  exact ⟨fun h i l => h ⟨i,l⟩,fun h i => h _ i.isLt⟩

theorem encoded (w : List Bool) (a b : Bool) :
    encoder.row (a::b::w) = input w.length (stream w) a b := by
  funext i
  rw [Encoding.row]
  dsimp only [encoder,load,payload,code]
  unfold input move
  split
  · rename_i hi
    rw [untouched _ _ _ _ (by omega),braid,labels_eq,if_pos (by omega)]
    have l : w.length≤(-1-(i-10*↑w.length)/26).toNat/3 := by omega
    have z : stream w ((-1-(i-10*↑w.length)/26).toNat/3)=false := by
      rw [stream,List.getElem?_eq_none l]; rfl
    simp only [tags,z,ite_self,lane,Period.read,List.length_ofFn,List.get_eq_getElem,
      List.getElem_ofFn]
    change (tile false).testBit _=(tile false).testBit _
    congr 1;omega
  rename_i lo
  simp only [List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · rw [show (↑(i- -68*↑w.length).toNat:Int)-78*↑w.length=i-10*↑w.length by omega]
  rename_i hi
  rw [untouched _ _ _ _ (by omega),braid,labels_eq,if_neg (by omega)]
  simp only [lane,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  change (tile false).testBit _=(tile false).testBit _
  congr 1;omega

theorem verdict (w : List Bool) (a b : Bool) :
    detector.eventually (encoder.row (a::b::w)) ↔ (a && b)=true := by
  simp only [Detector.eventually,measured,encoded,detects]

theorem equivalence (w : List Bool) (a b : Bool) :
    detector.eventually (encoder.row (a::b::w)) ↔ Rises (encoder.row (a::b::w)) := by
  simp only [Detector.eventually,measured,encoded,fires]

theorem timed (w : List Bool) :
    let x := encoder.row (true::true::w)
    detector.fires (run x (917+68*w.length)) ∧
      ∀ t<917+68*w.length, ¬detector.fires (run x t) := by
  simp only [measured,encoded]
  exact first _ _

end Rule30.HiddenSpark
