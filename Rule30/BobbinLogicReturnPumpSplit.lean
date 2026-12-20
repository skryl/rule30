import Rule30.BobbinLogicReturnPumpGrammar

/-! Split a parse at its last binary rule. A subtree covering a
piece of the repeating prefix can grow by whole blocks without
moving any of the later bits to a different position in the block. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pump
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {q B : Nat} {g : Grammar q} {u : Node q}

private theorem children {i : Fin q} {w : Word} (h : Parses g i w) (a : 1<w.length) :
    ∃j k x y, w=x++y ∧ g.pair i j k ∧ Parses g j x ∧ Parses g k y := by
  cases h with
  | leaf => simp at a
  | join z l r => exact ⟨_,_,_,_,rfl,z,l,r⟩

theorem Tight.down (h : Tight g B u) (z : 1<u.span) :
    (∃v, Link g u v ∧ Tight g B v ∧ v.span=u.span ∧ v.tail.length<u.tail.length) ∨
    (∃v w, Link g u v ∧ Tight g B v ∧ Link g u w ∧ Tight g B w ∧
      0<v.span ∧ 0<w.span ∧ u.span=v.span+w.span ∧ v.tail=[] ∧ w.tail=u.tail) := by
  have root : Parses g u.label (piece u.start u.span ++ u.tail) := h.1
  obtain ⟨j,k,x,y,e,r,l,m⟩ := children root (by rw [List.length_append,length];omega)
  have a := nonempty l
  have b := nonempty m
  by_cases p : x.length<u.span
  · right
    let d := u.span-x.length
    have dpos : 0<d := by unfold d; omega
    have s : u.span=x.length+d := by unfold d;omega
    have kx : piece u.start u.span=piece u.start x.length ++ piece (u.start+x.length) d := by
      rw [←split,←s]
    rw [kx,List.append_assoc] at e
    obtain ⟨e₁,e₂⟩ := List.append_inj e (length _ _)
    let v : Node q := ⟨j,u.start,x.length,[]⟩
    let w : Node q := ⟨k,u.start+x.length,d,u.tail⟩
    have hv : Covers g v 0 := by
      change Parses g j (piece u.start x.length ++ [])
      rw [List.append_nil,e₁]
      exact l
    have hw : Covers g w 0 := by
      change Parses g k (piece (u.start+x.length) d ++ u.tail)
      rw [e₂]
      exact m
    have lv : Link g u v := by
      intro n hn
      change Parses g j (piece u.start (x.length+35*n) ++ []) at hn
      rw [List.append_nil] at hn
      unfold Covers
      rw [show u.span+35*n=x.length+35*n+d by omega,split,List.append_assoc,
        same (show (u.start+(x.length+35*n))%35=(u.start+x.length)%35 by omega),e₂]
      exact .join r hn m
    have lw : Link g u w := by
      intro n hn
      unfold Covers
      rw [show u.span+35*n=x.length+(d+35*n) by omega,split,List.append_assoc,e₁]
      exact .join r l hn
    exact ⟨v,w,lv,lv.lower h hv,lw,lw.lower h hw,a,dpos,s,rfl,rfl⟩
  left
  have hx : (x.take u.span).length=u.span := by rw [List.length_take];omega
  have e' : piece u.start u.span ++ u.tail=x.take u.span ++ (x.drop u.span ++ y) := by
    rw [←List.append_assoc,List.take_append_drop,e]
  obtain ⟨w,t⟩ := List.append_inj e' ((length _ _).trans hx.symm)
  let v : Node q := ⟨j,u.start,u.span,x.drop u.span⟩
  have hv : Covers g v 0 := by
    change Parses g j (piece u.start u.span ++ x.drop u.span)
    rw [w,List.take_append_drop]
    exact l
  have lv : Link g u v := by
    intro n hn
    unfold Covers
    rw [t,←List.append_assoc]
    exact .join r hn m
  exact ⟨v,lv,lv.lower h hv,rfl,by dsimp only [v];rw [t,List.length_append];omega⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pump
