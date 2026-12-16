import Rule30.PentaTollEyeCausal
import Rule30.PentaTollEyeUniversal

/-! All stationary interpreter turns have this intervention
law without any hypothesis on the return signal. -/
namespace Rule30.Penta.Toll.Station.Driver
open Rule30.Two.Feedback hiding period
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false
variable {Q : Type} (u : Driver Q) {x z : Row} {j : Nat}

theorem alternate (h : u.fits x) (l : 0<j)
    (e : ∀i : Int,i<220 → z i=run x (period*(u.D*j)-344) i) :
    Five.Held (run z 344) (Eye.supply u.eyeProgram (u.D*j))
      (Eye.state (u.acc (u.contacts x) j) (z 220)) := by
  cases j with
  | zero => contradiction
  | succ j =>
    let r := u.D-1
    have a : r+1=u.D := by have := u.pos;unfold r;omega
    have b : r<u.D := by omega
    let k := u.D*j+r
    have c : k+1=u.D*(j+1) := by rw [Nat.mul_succ];unfold k;omega
    have w := ((u.eyeReady h).advance (u.eyeLaw x) k).1.installed
    rw [c] at w
    apply Eye.Card.alternate (p:=u.vals (u.contacts x) k) w
    · rw [u.cardEye _ _ b,eyeCard]
      exact decide_eq_true a
    · rw [u.cardEye _ _ b,u.valsAt _ _ _ b,eyeCard]
      dsimp only
      rw [eyeDest,if_pos a,acc]
    intro i p
    rw [e i p,←run_add,←c,Nat.mul_succ,show period*k+period-344=period*k+69193 by unfold period;omega]

theorem response (h : u.fits x) (l : 0<j)
    (e : ∀i : Int,i<220 → z i=run x (period*(u.D*j)-344) i) :
    run z 344 4=z 220 ∧ run z 344 5=run x (period*(u.D*j)) 5 ∧
    ∀i : Int,i<0 → run z 344 i=run x (period*(u.D*j)) i := by
  have a := u.alternate h l e
  have b : ∀q b,(Five.packet (Eye.state q b)).testBit 4=b ∧
      (Five.packet (Eye.state q b)).testBit 5=q := by decide +kernel
  rw [(u.register h j).2]
  exact ⟨(a.data 4 (by decide)).symm.trans (b _ _).1,(a.data 5 (by decide)).symm.trans (b _ _).2,
    fun i g => (a.base i g).trans ((u.eyeHeld h j).base i g).symm⟩

end Rule30.Penta.Toll.Station.Driver
