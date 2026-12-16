import Rule30.PentaTollEyeResponse

/-! Fixed periodic tails, a single fixed packet and a finite
eastern input. Only a physical return hypothesis remains in
the reduction for these standard encodings. -/
namespace Rule30.Penta.Toll.Eye
open DoubleRelay.Bobbin
set_option Elab.async false

def appendInput (e : Encoding) (r : Period) : Encoding where
  left := e.left
  right := r
  start _ := e.start []
  data w := e.data [] ++ w

theorem appendInput_left (e : Encoding) (r : Period) (w : List Bool)
    (i : Int) (a : i<e.start []+↑(e.data []).length) :
    (appendInput e r).row w i=e.row [] i := by
  simp only [Encoding.row,appendInput]
  split
  · rfl
  have l : (i-e.start []).toNat<(e.data []).length := by omega
  have g : (i-e.start []).toNat<(e.data []++w).length := by rw [List.length_append];omega
  rw [dif_pos g,dif_pos l,List.get_eq_getElem,List.get_eq_getElem,List.getElem_append_left l]

theorem appendInput_right (e : Encoding) (r : Period) (w : List Bool) (j : Nat) :
    (appendInput e r).row w (e.start []+↑(e.data []).length+↑j)=
      if a : j<w.length then w[j] else r.read (j-w.length) := by
  simp only [Encoding.row,appendInput,if_neg (by omega :
    ¬e.start []+↑(e.data []).length+↑j<e.start []),
    show (e.start []+↑(e.data []).length+↑j-e.start []).toNat=(e.data []).length+j by omega]
  by_cases a : j<w.length
  · have g : (e.data []).length+j<(e.data []++w).length := by rw [List.length_append];omega
    rw [dif_pos g,dif_pos a,List.get_eq_getElem,List.getElem_append_right (Nat.le_add_right _ _)]
    congr 1;omega
  have g : ¬(e.data []).length+j<(e.data []++w).length := by rw [List.length_append];omega
  rw [dif_neg g,dif_neg a,List.length_append]
  congr 1;omega

theorem edgeOfStock {Q : Type} (u : Station.Driver Q) :
    u.eyeCode.start []+↑(u.eyeCode.data []).length=8 := by
  simp only [Station.Driver.eyeCode,code,Diagonal.Packets.Spatial.encode,List.length_ofFn]
  omega

def input (r : Period) := appendInput Station.template.eyeCode r

theorem available (r : Period) (w : List Bool) : accepts ((input r).row w) := by
  intro i l
  exact appendInput_left Station.template.eyeCode r w i (by rw [edgeOfStock];exact l)

theorem atInput (r : Period) (w : List Bool) (j : Nat) :
    (input r).row w (8+↑j)=if a : j<w.length then w[j] else r.read (j-w.length) := by
  have h := appendInput_right Station.template.eyeCode r w j
  rw [edgeOfStock] at h
  exact h

theorem sufficient (r : Period) (p : Two.CM.Table) (σ : Two.CM.State) (w : List Bool)
    (g : Return p σ ((input r).row w)) :
    plate.eventually ((input r).row w) ↔ Two.CM.Terminates p σ :=
  (conditional p σ _ (available r w) g).2.1

end Rule30.Penta.Toll.Eye
