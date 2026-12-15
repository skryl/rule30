import Rule30.CompassBellCrestSelectorCascadeCode

namespace Rule30.HiddenTile.Selector.Cascade

def address (x : Row) (w : List Bool) (u : Tape) :=
  request (attach x u) (ray u.length) (date w u.length)

def bias (x : Row) (w : List Bool) (u : Tape) :=
  result (attach x (u++[(false,false)])) w (u.length+1)

theorem earlier (x : Row) (w : List Bool) (u v : Tape) :
    result (attach x (u++v)) w u.length=result (attach x u) w u.length := by
  have h := common x u v []
  rw [List.append_nil] at h
  rw [sight,sight,h.later _ _ (by omega)]

theorem live (x : Row) (w : List Bool) (u v : Tape) :
    address x w u=(result (attach x (u++v)) w u.length ^^
      trail (attach x (u++v)) (ray u.length) (date w u.length)) := by
  have h := common x u v []
  rw [List.append_nil] at h
  rw [address,←h.request,request,sight]

theorem lookup (x : Row) (w : List Bool) (u v : Tape) (a b : Bool) :
    result (attach x (u++(a,b)::v)) w (u.length+1)=
      (bias x w u ^^ action a b (address x w u)) := by
  rw [bias,sight,sight,step,show date w (u.length+1)=date w u.length+1 by unfold date;omega,
    (command_delta x u v [] a b false false).effect,
    Bool.xor_false,Bool.xor_false,live x w u ((a,b)::v),sight,request]

theorem retained (x : Row) (u v : Tape) (a b c d : Bool) (i : Int) (h : i<ray u.length-2) :
    attach x (u++(a,b)::v) i=attach x (u++(c,d)::v) i := by
  unfold ray at h
  rw [attach,attach,if_pos (by omega),if_pos (by omega)]
  unfold read
  dsimp only
  have e : ∃k,(-20-i).toNat/2-u.length=k+1 := ⟨(-20-i).toNat/2-u.length-1,by omega⟩
  obtain ⟨k,e⟩ := e
  rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
    e,List.getElem?_cons_succ,List.getElem?_cons_succ]

theorem flip (x : Row) (u v : Tape) (a b : Bool) :
    attach x (u++(!a,!b)::v)=toggle (attach x (u++(a,b)::v)) (ray (u.length+1)) := by
  funext i
  rw [toggle,step]
  by_cases f : i=ray u.length-2
  · rw [if_pos f,f,(command x u v (!a) (!b)).1,(command x u v a b).1]
  rw [if_neg f]
  by_cases g : i=ray u.length-1
  · rw [g,(command x u v (!a) (!b)).2,(command x u v a b).2]
    cases a <;> cases b <;> rfl
  by_cases r : i<ray u.length-2
  · exact retained _ _ _ _ _ _ _ _ r
  exact common x u _ _ _ (by omega)

theorem redirect (x : Row) (w : List Bool) (u : Tape) (a b : Bool) :
    address x w (u++[(!a,!b)])=
      (address x w (u++[(a,b)]) ^^ !odd (date w (u.length+1))) := by
  simp only [address,List.length_append,List.length_singleton,flip x u [] a b]
  exact swap _ _ _

theorem different (x : Row) (w : List Bool) (u v : Tape) (a b : Bool) :
    result (attach x (u++(!a,!b)::v)) w (u.length+1)=
      (!result (attach x (u++(a,b)::v)) w (u.length+1)) := by
  rw [flip,sight,sight,counter]

end Rule30.HiddenTile.Selector.Cascade
