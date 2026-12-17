import Rule30.TrackFugueMedium

/-! Literal letters between two fixed 230-cell periods. A change
of one input letter changes at most its own block. -/
namespace Rule30.TrackFugue
open HiddenTile.Ivy.Fifo (Word)
open Packet (Has)
set_option Elab.async false

def field (w : Word) : Field := fun i =>
  if i<0 then some false else w[i.toNat]?

def west : Period := ⟨List.ofFn (fun i : Fin 230 => (bits false 0).testBit (229-i.val)),by rw [List.length_ofFn];omega⟩
def east : Period := ⟨List.ofFn (fun i : Fin 230 => (stopBits 0).testBit i.val),by rw [List.length_ofFn];omega⟩
def code : Encoding where
  left := west
  right := east
  start _ := 0
  data w := List.ofFn fun i : Fin (230*w.length) => plane (field w) (↑i.val)

theorem length (w : Word) : (code.data w).length=230*w.length := by
  simp only [code,List.length_ofFn]

theorem placed (w : Word) : code.row w=plane (field w) := by
  funext j
  rw [Encoding.row]
  dsimp only [code]
  by_cases e : j<0
  · rw [if_pos e,plane,field,if_pos (by omega)]
    simp only [signal,Period.read,west,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
    congr 1;omega
  rw [if_neg e]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,show (↑(j-0).toNat:Int)=j by omega]
  next l =>
    simp only [List.length_ofFn] at l
    rw [plane,field,if_neg (by omega),List.getElem?_eq_none (by omega)]
    simp only [signal,Period.read,east,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
    congr 1;omega

theorem active (w : Word) (t i : Nat) (l : i<w.length) :
    Has (run (code.row w) t) (origin i t) 230 (bits w[i] t) := by
  rw [placed]
  have e : field w i=some w[i] := by
    rw [field,if_neg (by omega),show (↑i:Int).toNat=i by omega,List.getElem?_eq_getElem l]
  have h := block (field w) t (↑i)
  rw [e] at h
  exact h

theorem letter (u v : Word) (a : Bool) (t : Nat) :
    Has (run (code.row (u++a::v)) t) (origin u.length t) 230 (bits a t) := by
  have h := active (u++a::v) t u.length (by simp)
  simpa using h

theorem literal (u v : Word) (a : Bool) :
    code.row (u++a::v) (230*↑u.length+159)=a := by
  have h := letter u v a 0 159 (by decide)
  rw [origin,Int.natCast_zero,Int.add_zero] at h
  exact h.symm.trans (by cases a <;> decide +kernel)

theorem local_change (u v : Word) (a b : Bool) (t : Nat) (z : Int)
    (l : z<origin u.length t ∨ origin u.length t+230≤z) :
    run (code.row (u++a::v)) t z=run (code.row (u++b::v)) t z := by
  let j := (z-↑t)/230
  have k : j≠↑u.length := by unfold j;unfold origin at l;omega
  have same : field (u++a::v) j=field (u++b::v) j := by
    unfold field
    by_cases p : j<0
    · rw [if_pos p,if_pos p]
    rw [if_neg p,if_neg p]
    by_cases q : j.toNat<u.length
    · rw [List.getElem?_append_left q,List.getElem?_append_left q]
    rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
      show j.toNat-u.length=(j.toNat-u.length-1)+1 by omega]
    rfl
  rw [placed,placed,←Int.sub_add_cancel z (↑t:Int),sample,sample]
  rw [same]

end Rule30.TrackFugue
