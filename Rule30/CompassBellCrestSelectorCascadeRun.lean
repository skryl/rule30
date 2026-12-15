import Rule30.CompassBellCrestSelectorCascadeChoice

namespace Rule30.HiddenTile.Selector.Cascade

variable (a b c d : Bool) (w : List Bool) (u v : Tape) (e f : Bool)

theorem ordinary :
    result (board true a b c d (u++(e,f)::v) w) w (u.length+1)=
      (bias (Next.board true a b c d w) w u ^^
        action e f (address (Next.board true a b c d w) w u)) := by
  rw [encoded,lookup]

theorem first :
    result (board true a b c d (u++(!e,f)::v) w) w (u.length+1)≠
      result (board true a b c d (u++(e,f)::v) w) w (u.length+1) ↔
      address (Next.board true a b c d w) w u=false := by
  rw [ordinary,ordinary]
  exact (show ∀ p s e f : Bool,
    (p ^^ action (!e) f s)≠(p ^^ action e f s) ↔ s=false by decide) _ _ _ _

theorem second :
    result (board true a b c d (u++(e,!f)::v) w) w (u.length+1)≠
      result (board true a b c d (u++(e,f)::v) w) w (u.length+1) ↔
      address (Next.board true a b c d w) w u=true := by
  rw [ordinary,ordinary]
  exact (show ∀ p s e f : Bool,
    (p ^^ action e (!f) s)≠(p ^^ action e f s) ↔ s=true by decide) _ _ _ _

theorem one :
    board true a b c d (u++(!e,!f)::v) w=
      toggle (board true a b c d (u++(e,f)::v) w) (ray (u.length+1)) := by
  rw [encoded,encoded,flip]

theorem alter :
    result (board true a b c d (u++(!e,!f)::v) w) w (u.length+1)=
      (!result (board true a b c d (u++(e,f)::v) w) w (u.length+1)) := by
  rw [encoded,encoded,different]

theorem send (h : date w (u.length+1)%2=0) :
    address (Next.board true a b c d w) w (u++[(!e,!f)])=
      (!address (Next.board true a b c d w) w (u++[(e,f)])) := by
  rw [redirect,odd,decide_eq_false (by omega),Bool.not_false,Bool.xor_true]

theorem keep (h : date w (u.length+1)%2=1) :
    address (Next.board true a b c d w) w (u++[(!e,!f)])=
      address (Next.board true a b c d w) w (u++[(e,f)]) := by
  rw [redirect,odd,decide_eq_true h,Bool.not_true,Bool.xor_false]

end Rule30.HiddenTile.Selector.Cascade
