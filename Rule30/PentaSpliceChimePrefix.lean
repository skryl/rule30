import Rule30.PentaSpliceContinuous

/-! Recover a finite piece of a shielded control tape by verifying
its command and its forward image. This avoids evaluating the
recursive installer inside the kernel. -/
namespace Rule30.Penta.Splice.Chime
open Packet Plan.Packed Routing Routing.Op
open Rule30.Two.Feedback.Five (Held packet)
set_option Elab.async false
variable {x y : Row} {n m a b : Nat} {o : Routing.Op}

def Strip (x : Row) (n v : Nat) := Has x (-↑n) n v
private def raw (n v : Nat) : Row := fun j => v.testBit (j+↑n).toNat

private theorem covered (n v m : Nat) : Has (raw n v) (-↑n) m v := by
  intro i _
  rw [raw,show -↑n+↑i+(n:Int)=↑i by omega]
  simp

private theorem present (z : agree o.width (a >>> n) o.bits=true) :
    o.Present (raw (o.width+n) a) := by
  have f : Has (raw (o.width+n) a) (-↑o.width) o.width (a >>> n) := by
    intro i _
    rw [raw,Nat.testBit_shiftRight,show -↑o.width+↑i+↑(o.width+n:Nat)=↑(n+i:Nat)
      by omega]
    rw [Int.toNat_ofNat]
  exact f.replace (Nat.le_refl _) z

theorem reverse (s : o.Safe) (h : Strip x n b)
    (z : agree o.width (a >>> n) o.bits=true)
    (q : agree n (evolve a o.ticks) b=true) : Strip (o.load x) (o.width+n) a := by
  let y := raw (o.width+n) a
  have c : o.Present y := present z
  obtain ⟨f,t⟩ := Routing.Op.ready s x
  have link : Pins (o.turn y) n (o.turn (o.load x)) := by
    have g := ((covered (o.width+n) a (n+2*o.ticks)).after (m:=n)
      o.ticks (Nat.le_refl _)).replace (Nat.le_refl _) q
    intro j l e
    have w := (g (j+n).toNat (by omega)).symm.trans (h _ (by omega))
    rw [t j e]
    rw [show -(n:Int)+↑(j+n).toNat=j by omega,
      show -↑(o.width+n:Nat)+o.ticks+↑(j+n).toNat=j+o.ticks-↑o.width by omega] at w
    exact w
  have g := recover s c f link
  intro i l
  exact (covered (o.width+n) a (o.width+n) i l).trans (g _ (by omega) (by omega))

theorem left (h : LeftEq x y) (w : Strip y n a) : Strip x n a := by
  intro i l
  rw [h _ (by omega)]
  exact w i l

end Rule30.Penta.Splice.Chime
