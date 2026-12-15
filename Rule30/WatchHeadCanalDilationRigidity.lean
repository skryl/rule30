import Rule30.WatchHeadCanalDilationDecode
import Rule30.WatchHeadCanalOdd

/-! Sharing even a single complete moving bit history at contact
requires equal dyadic orders of the selected taps. The proof needs
neither a blank tail nor any particular program. -/
namespace Rule30.SparseTag.Square.Dilation
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal (Odd.multiple)
open Offset.Advance (onRay)
set_option maxRecDepth 4500

namespace Rigidity

theorem mismatch {q c : Clock} {r s a b : Nat}
    (h : q.P=2^r*(2*a+1)) (l : c.P=2^s*(2*b+1))
    {j k : Nat} (e : s+k<r+j) :
    let t := q.P*2^j*(2*b+1)
    Ruler.frame q.x t (q.tap j)≠q.x (q.tap j) ∧ Ruler.frame c.x t (c.tap k)=c.x (c.tap k) := by
  let i := r+j-s
  have d : q.P*2^j*(2*b+1)=c.P*2^i*(2*a+1) := by
    rw [h,l,Nat.mul_right_comm (2^r),Nat.mul_right_comm (2^s),←Nat.pow_add,←Nat.pow_add,
      show s+i=r+j by unfold i;omega,Nat.mul_right_comm]
  dsimp only
  refine ⟨(Odd.multiple (q.change j) b).1,?_⟩
  rw [d]
  exact (Odd.multiple (c.change i) a).2 _ (c.decreasing (by unfold i;omega))

theorem aligned {q c : Clock} {r s a b j k : Nat}
    (h : q.P=2^r*(2*a+1)) (l : c.P=2^s*(2*b+1))
    (u : ∀t,Ruler.frame q.x t (q.tap j)=Ruler.frame c.x t (c.tap k)) : r+j=s+k := by
  have v := u 0
  rw [Ruler.origin,Ruler.origin] at v
  rcases Nat.lt_trichotomy (r+j) (s+k) with e|e|e
  · have p := mismatch l h e
    exact False.elim (p.1 ((u _).symm.trans (p.2.trans v)))
  · exact e
  have p := mismatch h l e
  exact False.elim (p.1 ((u _).trans (p.2.trans v.symm)))

theorem moving {q c : Clock} {r s a b j k : Nat}
    (h : q.P=2^r*(2*a+1)) (l : c.P=2^s*(2*b+1)) (u v : Nat)
    (agree : ∀t,Ruler.frame (run q.x (q.P*u)) t (q.tap j+↑(q.P*u))=
      Ruler.frame (run c.x (c.P*v)) t (c.tap k+↑(c.P*v))) : r+j=s+k := by
  apply aligned (q:=Offset.Advance.clock q u) (c:=Offset.Advance.clock c v) h l
  intro t
  rw [onRay,onRay]
  exact agree t

theorem common {q c : Clock} {r s a b j k : Nat}
    (h : q.P=2^r*(2*a+1)) (l : c.P=2^s*(2*b+1)) (u v : Nat)
    (eq : q.tap j+↑(q.P*u)=c.tap k+↑(c.P*v))
    (upper : ∀i≥q.tap j+↑(q.P*u),run q.x (q.P*u) i=run c.x (c.P*v) i) :
    r+j=s+k := by
  apply moving h l u v
  intro t
  rw [←eq]
  exact Ruler.same upper _ _ (Int.le_refl _)

theorem fixed {q c : Clock} {j k : Nat} (h : q.P=c.P) (u v : Nat)
    (agree : ∀t,Ruler.frame (run q.x (q.P*u)) t (q.tap j+↑(q.P*u))=
      Ruler.frame (run c.x (c.P*v)) t (c.tap k+↑(c.P*v))) : j=k := by
  have aux {a b : Clock} {i l : Nat} (e : a.P=b.P)
      (r : ∀t,Ruler.frame a.x t (a.tap i)=Ruler.frame b.x t (b.tap l)) : i≤l := by
    apply Nat.le_of_not_lt
    intro d
    have z := r 0
    rw [Ruler.origin,Ruler.origin] at z
    apply (a.change i).1
    rw [Clock.row,r,e,←Clock.row,(b.change i).2 _ (b.decreasing d),z]
  have t : ∀t,Ruler.frame (Offset.Advance.clock q u).x t ((Offset.Advance.clock q u).tap j)=
      Ruler.frame (Offset.Advance.clock c v).x t ((Offset.Advance.clock c v).tap k) := by
    intro i
    rw [onRay,onRay]
    exact agree i
  have e : (Offset.Advance.clock q u).P=(Offset.Advance.clock c v).P := h
  exact Nat.le_antisymm (aux e t) (aux e.symm (fun i => (t i).symm))

end Rigidity

theorem conserved (n : Nat) (xs w : Bits) :
    let q := clock n xs w
    q.P*2^(tapIndex n xs)=2^(28+Bars.tapIndex n (base xs.length)) := by
  dsimp only
  rw [period,rate,factor,Nat.mul_assoc,←Nat.pow_add,tapIndex,←Nat.add_assoc (order xs),address,
    ←Nat.pow_add];rfl

theorem different (n : Nat) (xs ys : Bits) (e : xs.length=ys.length)
    (h : Bars.highs xs<Bars.highs ys) :
    command n xs<command n ys ∧ rate ys<rate xs := by
  have a := levels xs
  have b := levels ys
  constructor
  · rw [command,command,Bars.indexAt,Bars.indexAt,modeCount,modeCount,e,highCount,highCount,
      Bars.command,Bars.command];omega
  rw [rate,rate,factor,factor,orderEq,orderEq]
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_of_lt (by decide : 1<2) (by omega)) (by decide)

end Rule30.SparseTag.Square.Dilation
