import Rule30.CompassBellCrestSelectorCarrySignal

/-!
For any initial tape, compare an ordinary sample at m with the
coefficient of all m fresh first fields in the sample at 2m.
The earlier sample at the very same ray supplies the polarity.
-/
namespace Rule30.HiddenTile.Selector.Cascade
open Ruler (frame)

theorem twice (x : Row) (j : Int) (k t : Nat) (p : t<2^k) :
    cube x j (2^k) (t+2^k+2^k)=(frame x t j ^^ frame x (t+2^k) j) := by
  have h := across x j k (t+2^k)
  rw [response _ _ _ _ p] at h
  exact (show ∀ a b d : Bool,(!a ^^ d)=(!b) → d=(a ^^ b) by decide) _ _ _ h

theorem controls (x : Row) (w : List Bool) (u : Tape) (v : List Bool) (k : Nat)
    (e : u.length=2^k) (f : v.length=u.length) (p : date w 0<u.length) :
    aggregate x u v (date w (u.length+u.length))=
      (frame (attach x u) (date w 0) (ray u.length) ^^ result (attach x u) w u.length) := by
  have h := common x u (zero v) []
  rw [List.append_nil,e] at h
  rw [aligned,sight,show date w (u.length+u.length)=date w 0+u.length+u.length by
    unfold date;omega,show date w u.length=date w 0+u.length by unfold date;omega,f,e,
    twice _ _ _ _ (by omega),h.later _ _ (by omega),h.later _ _ (by omega)]

theorem directs (x y : Row) (w : List Bool) (u : Tape) (v : List Bool) (k : Nat)
    (e : u.length=2^k) (f : v.length=u.length) (p : date w 0<u.length) :
    aggregate x u v (date w (u.length+u.length))≠
      aggregate y u v (date w (u.length+u.length)) ↔
    result (attach x u) w u.length≠result (attach y u) w u.length := by
  rw [controls _ _ _ _ _ e f p,controls _ _ _ _ _ e f p,
    before x y u _ _ (by unfold ray;omega)]
  exact (show ∀ a b c : Bool,(a ^^ b)≠(a ^^ c) ↔ b≠c by decide) _ _ _

end Rule30.HiddenTile.Selector.Cascade
