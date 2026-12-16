import Rule30.FlareInterceptHeads

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept
open Mill (base point Station Arrival First trace double event slide delta incoming)
open Mill.Socket (bare Quiet)
set_option Elab.async false

def left : Period where
  bits := List.ofFn fun i : Fin 143 => bit (58-↑i.val)
  positive := by rw [List.length_ofFn];decide
def right : Period where
  bits := List.ofFn fun i : Fin 143 => bit (60+↑i.val)
  positive := by rw [List.length_ofFn];decide

/-- Locate the data cell by input length and copy the complement
of the final letter. Both periodic exteriors are fixed. -/
def code : Encoding where
  left := left
  right := right
  start w := point (slot (w.length/2))
  data w := [!(w.getLast?.getD true)]

variable {m : Nat} (v : Bool)

theorem data (h : 0<m) : code.data (input m v)=[v] := by
  have g : pairs m=pairs (m-1)++[false,true] :=
    by rw [show [false,true]=pairs 1 by rfl,join,Nat.sub_add_cancel h]
  cases v <;> simp [code,input,extra,g]

theorem origin (m : Nat) : code.start (input m v)=point (slot m) := by
  dsimp only [code]
  rw [input,List.length_append,size,show (2*m+(extra v).length)/2=m by
    cases v <;> simp [extra] <;> omega]

theorem encoded (h : 0<m) : code.row (input m v)=seed m v := by
  funext j
  rw [Encoding.row,origin,data _ h,seed,board]
  dsimp only [code]
  split
  · simp only [left,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,
      if_neg (show j≠point (slot m) by omega),Mill.Socket.bare]
    exact same (by unfold point base at *;omega)
  split
  · rename_i l
    rw [List.length_cons,List.length_nil] at l
    have e : j=point (slot m) := by omega
    rw [if_pos e]
    have r : ∀ i : Fin [v].length,[v].get i=v := by
      rintro ⟨i,u⟩
      change i<1 at u
      cases i
      · rfl
      omega
    exact r _
  rename_i l
  rw [List.length_cons,List.length_nil] at l
  simp only [right,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,
    if_neg (show j≠point (slot m) by omega),Mill.Socket.bare,List.length_cons,List.length_nil]
  exact same (by unfold point base at *;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept
