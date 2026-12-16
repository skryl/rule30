import Rule30.DoubleRelayBobbinEdgeOutput

/-! Exact support of the three passes on an arbitrary genuine sample
stream. This will permit clock-free recognition of the two edges. -/
namespace Rule30.DoubleRelay.Bobbin.Eight.Edge
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Bobbin (copies)
set_option Elab.async false

def Hit (n d : Nat) :=
  (d<8*n ∧ d%8=0) ∨ (8*n≤d ∧ d<12*n ∧ d%4=1) ∨
    (12*n≤d ∧ ((d-12*n)%8=2 ∨ (d-12*n)%8=7))

private theorem atCommand (i : Fin 8) (w : Word) (t : Nat) (l : t<w.length) :
    (iterateSource CTS.next (state grow i w) t).tape.head?=w[t]? := by
  have e := Code.passBy (p:=program grow) i (w.take t) (w.drop t)
  rw [List.length_take,Nat.min_eq_left (by omega),List.take_append_drop] at e
  rw [state,e]
  change (w.drop t++_).head?=_
  have u : w.drop t≠[] := by
    rw [←List.length_pos_iff,List.length_drop]
    omega
  rw [←List.head?_drop]
  cases g : w.drop t with
  | nil => contradiction
  | cons => rfl

private theorem repeatedWord (w : Word) (n j : Nat) (l : j<w.length*n) :
    (copies w n)[j]?=w[j%w.length]? := by
  induction n generalizing j with
  | zero => simp at l
  | succ n ih =>
    rw [copies]
    by_cases a : j<w.length
    · rw [List.getElem?_append_left a,Nat.mod_eq_of_lt a]
    rw [Nat.mul_succ] at l
    rw [List.getElem?_append_right (by omega),ih _ (by omega)]
    rw [show (j-w.length)%w.length=j%w.length by
      calc
        _ = (j-w.length+w.length)%w.length := (Nat.add_mod_right _ _).symm
        _ = _ := by rw [Nat.sub_add_cancel (by omega)]]

private theorem readP (j : Nat) : P[j%8]?=some true ↔ j%8=0 := by
  let i : Fin 8 := ⟨j%8,by omega⟩
  have e : ∀a : Fin 8,P[a.val]?=some true ↔ a.val=0 := by decide
  exact e i

private theorem readW (j : Nat) : W[j%4]?=some true ↔ j%4=1 := by
  let i : Fin 4 := ⟨j%4,by omega⟩
  have e : ∀a : Fin 4,W[a.val]?=some true ↔ a.val=1 := by decide
  exact e i

private theorem readUV (j : Nat) :
    (U++V)[j%8]?=some true ↔ j%8=2 ∨ j%8=7 := by
  let i : Fin 8 := ⟨j%8,by omega⟩
  have e : ∀a : Fin 8,(U++V)[a.val]?=some true ↔ a.val=2 ∨ a.val=7 := by decide
  exact e i

private theorem readChoice (n j : Nat) (l : j<4*n) :
    (choice n)[j]?=some true ↔ j%8=2 ∨ j%8=7 := by
  have a : (copies (U++V) (n/2)).length=8*(n/2) := by rw [copies.length];rfl
  have b : (U++V).length=8 := rfl
  rw [choice,←readUV]
  by_cases e : j<8*(n/2)
  · rw [List.getElem?_append_left (by omega),repeatedWord _ _ _ (by rw [b];omega),b]
  rw [List.getElem?_append_right (by omega),a,if_neg (by omega)]
  rw [List.getElem?_append_left (show j%8<U.length by change j%8<4;omega)]
  rw [show j-8*(n/2)=j%8 by omega]

private theorem rawHit (n d : Nat) (l : d<16*n) : signal n d=true ↔ Hit n d := by
  have h : signal n d=true ↔
      (iterateSource CTS.next (start grow n) d).tape.head?=some true := by
    change ((queue grow n d).head?).getD false=true ↔ (queue grow n d).head?=some true
    cases (queue grow n d).head? <;> simp
  rw [h,Hit]
  by_cases e : d<8*n
  · rw [start,atCommand _ _ _ (by rw [input.length];omega),input,
      repeatedWord _ _ _ (by change d<8*n;omega),show P.length=8 from rfl,readP]
    omega
  by_cases a : d<12*n
  · conv => lhs;rw [show d=8*n+(d-8*n) by omega,Code.plus,firstAt]
    have h : W.length=4 := rfl
    rw [atCommand _ _ _ (by rw [copies.length,h];omega),repeatedWord _ _ _ (by rw [h];omega),h,readW]
    omega
  conv => lhs;rw [show d=12*n+(d-12*n) by omega,Code.plus,secondAt]
  rw [atCommand _ _ _ (by rw [choice.length];omega),readChoice _ _ (by omega)]
  omega

theorem pattern {n : Nat} {x : Nat → Bool} (g : Trace n x) (k d : Nat)
    (l : d<16*value grow n k) : x (clock grow n k+d)=true ↔ Hit (value grow n k) d := by
  rw [exactSignal g,signal,shiftQueue]
  exact rawHit _ _ l

end Rule30.DoubleRelay.Bobbin.Eight.Edge
