import Rule30.CouplerStripeSelectBankVoteEastRulerSignal
import Rule30.CouplerStripeSelectBankVoteEastRulerOrder

/-! A clock return up to a marker, with the marker
itself opposite, flips the answer and the immediate-vs-wait
choice at that depth on every time translation. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler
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

structure Toggles (x : Row) (j : Nat) (p : Point) (m d k : Nat) : Prop where
  earlier : ∀l : Nat,l<k →
    bit x j (send p (m+d)) l=bit x j (send p m) l ∧
    delay x j (send p (m+d)) l=delay x j (send p m) l
  dates : ∀l : Nat,l≤k+1 → Bridge.date x j (send p (m+d)) l=
    (p.tick+p.tick)*d+Bridge.date x j (send p m) l
  answer : bit x j (send p (m+d)) k=(!bit x j (send p m) k)
  flag : immediate x j (send p (m+d)) k=(!immediate x j (send p m) k)

variable {x : Row} {j m d k i : Nat} {p r : Point} {q : Nat → Point}

theorem toggle (h : Seed x j) (v : Bridge.Ready x r)
    (t : r.tick=(p.tick+p.tick)*d) (e : Bridge.marker r=place p k) (m : Nat) :
    Toggles x j p m d k := by
  have u : Visit x r.tick r.slot r.side := v
  have c : Shared (Bridge.marker r+1) (right x r.tick) x := prefixCycle h u
  have z : right x r.tick (Bridge.marker r)=(!x (Bridge.marker r)) := by
    rw [blank h _ (by have := Bridge.atMarker r;have := u.size;omega)]
    exact u.gap.mark
  rw [t,e] at c z
  unfold place at c z
  have y : Depth.slot p.slot+1<↑j := by have := h.size;have := Flow.negative p.slot;omega
  constructor
  · intro l b
    rw [bit_shift,delay_shift]
    exact ⟨Flow.equalOutput (i:=Depth.slot p.slot) c j _ l (by unfold Flow.site;omega),
      Flow.equalPause (i:=Depth.slot p.slot) c j _ (l+1) (by unfold Flow.site;omega)⟩
  · intro l b
    rw [date_shift]
    exact congrArg _ (Flow.equalDate (i:=Depth.slot p.slot) c j _ l (by unfold Flow.site;omega))
  · rw [bit_shift]
    exact Flow.flipOutput c z j _
  rw [immediate,immediate,delay_shift]
  have o := Flow.opposite (beacon h) y c z (Bridge.first (send p m))
  exact (show ∀a b : Nat,(a=0 ↔ b≠0) → decide (a=0)=(!decide (b=0)) by
    intro a b w;by_cases e : b=0 <;> simp [e] at w ⊢ <;> simp [w]) _ _ o

theorem Levels.toggles (a : Levels x p q) (h : Seed x j) (m i u : Nat) :
    Toggles x j p m (2^i*(2*u+1)) (index p (q i)) := by
  apply toggle h (sent h (a.visits i) u) _ (a.place h i)
  simp only [send,a.times,pulse,Nat.mul_assoc]

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler
