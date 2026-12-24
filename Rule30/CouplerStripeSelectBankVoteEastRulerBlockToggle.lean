import Rule30.CouplerStripeSelectBankVoteEastRulerBlockShift

/-! At any phase whose chain reaches the tested
marker from a shallower payload, the same half-period both
reverses that answer and switches its timing decision. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Block
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required
open Bridge (Before)

structure Change (x : Row) (j : Nat) (p t : Point) (m d k : Nat) : Prop where
  earlier : ∀l : Nat,l<k →
    bit x j (atBlock p t (m+d)) l=bit x j (atBlock p t m) l ∧
    delay x j (atBlock p t (m+d)) l=delay x j (atBlock p t m) l
  dates : ∀l : Nat,l≤k+1 → Bridge.date x j (atBlock p t (m+d)) l=
    (period p)*d+Bridge.date x j (atBlock p t m) l
  answer : bit x j (atBlock p t (m+d)) k=(!bit x j (atBlock p t m) k)
  flag : immediate x j (atBlock p t (m+d)) k=(!immediate x j (atBlock p t m) k)

variable {x : Row} {j m d k i : Nat} {p r t : Point} {q : Nat → Point}

theorem toggle (h : Seed x j) (v : Bridge.Ready x r)
    (ts : r.tick=(period p)*d) (e : Bridge.marker r=place t k) (m : Nat) :
    Change x j p t m d k := by
  have u : Visit x r.tick r.slot r.side := v
  have c : Shared (Bridge.marker r+1) (right x r.tick) x := prefixCycle h u
  have z : right x r.tick (Bridge.marker r)=(!x (Bridge.marker r)) := by
    rw [blank h _ (by have := Bridge.atMarker r;have := u.size;omega)]
    exact u.gap.mark
  rw [ts,e] at c z
  unfold place at c z
  have y : Depth.slot t.slot+1<↑j := by have := h.size;have := Flow.negative t.slot;omega
  constructor
  · intro l b
    rw [bit_shift,delay_shift]
    exact ⟨Flow.equalOutput (i:=Depth.slot t.slot) c j _ l (by unfold Flow.site;omega),
      Flow.equalPause (i:=Depth.slot t.slot) c j _ (l+1) (by unfold Flow.site;omega)⟩
  · intro l b
    rw [date_shift]
    exact congrArg _ (Flow.equalDate (i:=Depth.slot t.slot) c j _ l (by unfold Flow.site;omega))
  · rw [bit_shift]
    exact Flow.flipOutput c z j _
  rw [immediate,immediate,delay_shift]
  have o := Flow.opposite (beacon h) y c z (Bridge.first (atBlock p t m))
  exact (show ∀a b : Nat,(a=0 ↔ b≠0) → decide (a=0)=(!decide (b=0)) by
    intro a b w;by_cases e : b=0 <;> simp [e] at w ⊢ <;> simp [w]) _ _ o


theorem located (u v : Point) (l : u.slot<v.slot) :
    Bridge.marker v=place u (index u v) := by
  have := Bridge.atMarker v
  rw [Bridge.level,index,Depth.slot]
  omega

theorem half (a : Levels x p q) (h : Seed x j) (m i : Nat) (l : t.slot<(q i).slot) :
    Change x j p t m (2^i) (index t (q i)) := by
  apply toggle h (a.visits i) _ (located t (q i) l)
  exact a.times i

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Block
