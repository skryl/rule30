import Rule30.MiniFront

/-!
At every sufficiently deep stage a new ray first leaves the fixed
periodic background. Its old bit was zero. On the preceding tick the
two controlling sites had changed from 11 in the stock to 00.
-/
namespace Rule30.Diagonal.Packets.Mini.Contact
open Ground (right)

def ray (a : Nat) : Int := -25696-40*a

structure First (r : Row) (a : Nat) : Prop where
  prior : ∀ t < 28*a+9, right r t (ray a) = right stock t (ray a)
  value : right r (28*a+9) (ray a) = false
  stock_value : right stock (28*a+9) (ray a) = true

private theorem approach (r : Row) (q a t : Nat) (hq : q≤a)
    (ht : 28*q+t<28*a+9) (small : t<28)
    (h : Ground.EqualTo (front r q) base (-4)) :
    right r (28*q+t) (ray a) = right stock (28*q+t) (ray a) := by
  let i := ray a+40*q
  have e : right r (28*q+t) (ray a) = right base t i := by
    rw [follow]
    exact Spatial.cone (fun l hl => h _ (by unfold ray;omega))
  rw [e,follow stock,stock_front]
  change right base t i = right stock t i
  by_cases z : q=a
  · rw [show i= -25696 by unfold i ray;omega]
    exact (first t (by omega)).1.trans (if_neg (by omega))
  by_cases one : q+1=a
  · rw [show i= -25736 by unfold i ray;omega]
    exact earlier t small
  rw [witness]
  exact Spatial.cone (fun _ _ => agrees _ (by unfold i ray;omega))

theorem activation (xs : Records) (x : Bool) (a : Nat) (far : 94*xs.length≤a) :
    First (row xs x) a := by
  constructor
  · intro t ht
    let q := t/28
    let u := t%28
    have e : t=28*q+u := by unfold q u;omega
    rw [e]
    by_cases le : xs.length≤q
    · exact approach _ _ _ _ (by unfold q;omega) (by omega) (by unfold u;omega)
        (standard _ _ _ le)
    apply Spatial.cone
    intro l hl
    exact (fixed xs x).2 _ (by unfold radius ray;unfold q u at *;omega)
  · rw [follow,show ray a+40*a= -25696 by unfold ray;omega,
      common _ (stable xs x a (by omega)) _ (by decide) _ (by decide)]
    exact (first 9 (by decide)).1
  · rw [follow,stock_front,show ray a+40*a= -25696 by unfold ray;omega]
    exact (first 9 (by decide)).2 rfl

private theorem local_check : ∀ l : Fin 3,
    (Packet.evolve segment 8).testBit (40+l.val) = false ∧
      stock (-25696+(l.val:Int)+9045*8)=decide (0<l.val) := by decide +kernel

theorem trigger (xs : Records) (x : Bool) (a : Nat) (le : xs.length≤a)
    (l : Nat) (hl : l≤2) :
    right (row xs x) (28*a+8) (ray a+l) = false ∧
      right stock (28*a+8) (ray a+l) = decide (0<l) := by
  have g := local_check ⟨l,by omega⟩
  dsimp only at g
  have h := after block 8 (m:=43) (by decide) (40+l) (by omega)
  rw [show (-25736:Int)+↑(40+l:Nat) = -25696+l by omega] at h
  rw [follow,follow stock,stock_front,
    show ray a+l+40*a= -25696+l by unfold ray;omega,
    common _ (stable xs x a le) _ (by decide) _ (by omega),← h,rotated]
  exact g

end Rule30.Diagonal.Packets.Mini.Contact
