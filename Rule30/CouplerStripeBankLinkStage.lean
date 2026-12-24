import Rule30.CouplerStripeBankLinkView

/-! Each intermediate operand and unread suffix appear at literal physical sites of the row entering the rank loader. -/
namespace Rule30.WriteChain.Bank.Link
open Duplex (Bits)
open Rule30.Coupler
open Coupler.Stripe (ray Tail)
open Pin (compute span elapsed tape)
open Strip.Head.Train.Compare.Order
open Strip.Head.Train.Compare.Order.Bridge (line site)
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed displacement target tap)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {p : Bits} {xs : List Bits} {d : Nat}

theorem boundary (h : schedule p xs d) (a b n : Nat) (w : Nat → Bool)
    (ys zs : List Bits) (e : code xs=ys++zs) :
    let x := machine p xs d a b n w
    let u := time d a b
    let i := elapsed ys zs
    let q := compute (Pin.step p (test a b)) ys
    let j := ↑u-↑i-origin xs d a b n
    run x (u+i) (j+8)=q.2 ∧ run x (u+i) (j+9)=q.1 ∧
      ∀k,range (span zs) k → run x (u+i) (j+k)=tape q zs k := by
  have g := ready h a b n w
  rw [e] at g
  have z := Pin.physical _ _ _ _ _ g
  dsimp only at z ⊢
  simp only [viewAt] at z
  have f (u i r k : Int) : u-i-r+k=u-i+k-r := by omega
  exact ⟨(by rw [f];exact z.1),(by rw [f];exact z.2.1),fun k l => by rw [f];exact z.2.2 k l⟩

theorem position (xs : List Bits) (d a b n : Nat) :
    ↑(time d a b)-↑(waitFor xs)-origin xs d a b n+8=
      (↑(tap n):Int)-↑(duration xs d a b) := by
  unfold origin displacement port duration
  omega

theorem crossing (h : schedule p xs d) (a b n : Nat) (w : Nat → Bool) :
    let x := machine p xs d a b n w
    let t := duration xs d a b
    let k : Int := ↑(tap n)-↑t
    run x t k=answer p xs (test a b) ∧ run x t (k+1)=true := by
  have e := boundary h a b n w (code xs) [] (List.append_nil _).symm
  dsimp only at e ⊢
  rw [finished] at e
  rw [←position]
  rw [show ∀j : Int,j+8+1=j+9 from fun j => by omega]
  exact ⟨e.1,e.2.1⟩

end Rule30.WriteChain.Bank.Link
