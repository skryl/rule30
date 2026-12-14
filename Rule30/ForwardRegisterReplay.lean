import Rule30.ForwardRegisterTick

/-!
At the write the first bit contains the answer. Before reloading,
all the data bits can act in parallel on their neighbors. In fact
the whole forward cone that stays inside the raw register repeats
after the gap. This remains true after a change anywhere above the
strict prefix at the chosen sampling time.
-/
namespace Rule30.ForwardRegister
open RingScan
open Arithmetic (Agree)
open ForwardWall (Through flipSite)
open ForwardQuarter (dest)

variable {b : Board} {y z : Tape} {g k t j : Nat}

theorem cone (e : Agree b.W (b.high y) (b.high z))
    (l : 2*t≤j) (r : j<b.W) :
    steps y t (b.u+j)=steps z t (b.u+j) := by
  induction t generalizing j with
  | zero => exact e j r
  | succ t ih =>
    obtain ⟨i,rfl⟩ : ∃ i, j=i+2 := ⟨j-2,by omega⟩
    rw [←Nat.add_assoc,steps,steps,push,push,
      show b.u+i+2=b.u+(i+2) by omega,show b.u+i+1=b.u+(i+1) by omega,
      ih (j:=i+2) (by omega) r,ih (j:=i+1) (by omega) (by omega),
      ih (j:=i) (by omega) (by omega)]

namespace Clock

theorem replay (h : Clock b g) (e : b.Stem y k) (l : 2*t≤j) (r : j<b.W) :
    steps (steps y g) t (b.u+j)=steps y t (b.u+j) :=
  cone (h.keep e).2 l r

theorem staggered (h : Clock b g) (e : b.Stem y k)
    (a : Through z (steps y t) (b.u-1)) (l : 2*t≤j) (r : j<b.W) :
    steps z g (b.u+j)=z (b.u+j) := by
  have p : b.Stem (passes z t) k := by
    have m : Through (passes z t) y (b.u-1) := by
      apply ForwardReach.backward (t:=t)
      rw [cancel]
      exact a
    exact fun i r => (m i r).trans (e _ r)
  have u := h.replay p l r
  rwa [ForwardQuarter.commute,cancel] at u

theorem transfer (h : Clock b g) (e : b.Stem y k) (r : j<b.m) :
    let u := b.u+j
    let v := dest y u
    let t := ForwardQuarter.wait y u
    let z := flipSite y u
    (v=u+1 ∨ v=u+2) ∧ v<b.u+b.W ∧ (t=1 ∨ t=2) ∧ t<g ∧
    steps y t v=(y v ^^ y u) ∧
    dest z u=v ∧ ForwardQuarter.wait z u=t ∧ steps z t v=(!steps y t v) ∧
    b.Stored (steps y g) y ∧ b.Stored (steps z g) z ∧
    ∀ i<b.W, b.high (steps z g) i=(if i=j then !b.high (steps y g) i
      else b.high (steps y g) i) := by
  have a := h.valid.base
  have w : 2≤b.u+j := by omega
  have c := ForwardQuarter.read y w
  have d := ForwardQuarter.edited y w
  have p : b.Stem (flipSite y (b.u+j)) k := by
    intro i hi
    rw [flipSite,if_neg (show i≠b.u+j by omega),e i hi]
  have u := h.keep e
  have v := h.keep p
  have := h.order.1
  have := c.2.1
  refine ⟨c.1,by have := c.1;dsimp [Board.W];omega,c.2.1,by omega,c.2.2,d.1,d.2.1,d.2.2.1,u,v,?_⟩
  intro i hi
  rw [v.2 i hi,u.2 i hi]
  simp [Board.high,flipSite]

end Clock
end Rule30.ForwardRegister
