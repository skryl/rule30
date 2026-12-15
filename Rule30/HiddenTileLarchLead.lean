import Rule30.HiddenTileLarchSource

/-! The physical pair follows a common phase even before the
sender has released its signal. The first detector tick is zero. -/
namespace Rule30.HiddenTile.Larch
open Yew (stride ray panel)
open Ruler (frame)
open Rotor.Front.Pair.Compass (stock bit)
open Fir (view)

def base (t : Nat) := stock (84+t)

variable {x : Row} {t w k : Nat} {b : Bool} {i : Int}

theorem base.next (t : Nat) : base (12965+t)=phase t := by
  funext j
  rw [base,phase,stock,stock]
  exact bit.same (by omega)

theorem margin (w k : Nat) (l : 2≤w) : 100000≤address w k := by
  have g : 4≤2^w := Nat.pow_le_pow_right (by decide : 0<2) l
  have a := span.eq w k
  have d : 101*2^w≤beat w*(k+1) := by
    unfold beat
    rw [Nat.mul_succ]
    omega
  unfold address stride
  omega

theorem Base.before (g : Base (transmitter x w k) b w k) (l : 2≤w)
    (p : t≤12965) (h : -1≤i) (u : i≤0) :
    frame x t i=base t i := by
  let y := transmitter x w k
  let z := Yew.graft y (panel identity Elm.wall)
  have e : Yew.Entry z b identity Elm.wall := ⟨g.1,fun _ a => if_pos a⟩
  have d : Elm.Output (run z) 12965 b := by
    have q := e.emits
    rw [identity.use] at q
    exact q
  have q : Routing.Op.Pins (mount (span w k)) (-(ray (span w k))).toNat Elm.wall := by
    intro j a _
    rw [mount,if_neg (by unfold ray at *;omega)]
  have same : ∀j : Int, j≥ -(address w k:Int)-1 → y j=z j := by
    intro j a
    unfold z Yew.graft
    split
    · rename_i f
      rw [show y j=source w k j from g.2 _ (by omega) f]
      apply Yew.panel.pins identity q _ _ f
      unfold address at a;rw [stride.eq] at a;omega
    rfl
  have yx : frame x t i=frame y t (i-↑(address w k)) := by
    unfold y transmitter
    rw [←Yew.shift,view,show (address w k:Int)+(i-↑(address w k))=i by omega]
  rw [yx,Ruler.same same _ _ (by omega),frame]
  have a := d.past p (i-↑(address w k)+↑t-10) (by have := margin w k l;omega)
  rw [view,show (10:Int)+(i-↑(address w k)+↑t-10)=i-↑(address w k)+↑t by omega] at a
  have f := span.eq w k
  unfold beat at f
  rw [Nat.mul_assoc] at f
  rw [a,base,stock]
  exact bit.same (by unfold address stride;omega)

end Rule30.HiddenTile.Larch
