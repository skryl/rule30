import Rule30.CouplerStripeBankLinkPort

/-! Transfer into an arbitrary rank without any divisibility condition on the transfer date. Western and eastern initial sites belong to separate parts of the encoder. -/
namespace Rule30.WriteChain.Bank.Link
open Duplex (Bits)
open Rule30.Coupler
open Coupler.Stripe (ray Tail)
open Pin (compute step span elapsed tape)
open Strip.Head.Train.Compare.Order
open Strip.Head.Train.Compare.Order.Bridge (line site)
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed displacement target tap)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def mount (x y : Row) (t d n : Nat) (w : Nat → Bool) :=
  shift (Bridge.join (wire y d) (target t n w) t x (port d)) (displacement t n)

variable {x y : Row} {t d : Nat} {q : Bool}

theorem load (h : Contact x y t d q) (n : Nat) (w : Nat → Bool) :
    installed (mount x y t d n w) t n w q := by
  obtain ⟨a,b,c⟩ := Bridge.transfer h.before h.now (target t n w)
  rw [scan] at b c
  dsimp only [Prod.fst,Prod.snd] at b c
  rw [installed,mount,translate]
  refine ⟨?_,?_,?_⟩
  · intro i l
    have e := a (i-(↑(tap n)-1)) (by omega)
    rw [Bridge.east,shift,target,shift,show ↑(tap n)-1+(i-(↑(tap n)-1))=i by omega] at e
    rw [shift,displacement,show (2:Int)*↑t-(↑(tap n)-1)+i=2*↑t+(i-(↑(tap n)-1)) by omega]
    exact e
  · rw [shift,displacement,show (2:Int)*↑t-(↑(tap n)-1)+↑(tap n)=2*↑t+1 by omega]
    exact b
  rw [shift,displacement,show (2:Int)*↑t-(↑(tap n)-1)+(↑(tap n)+1)=2*↑t+2 by omega]
  exact c

theorem identical (x x' y : Row) (t d n : Nat) (w : Nat → Bool) :
    Carrier.Agree (-displacement t n) (mount x y t d n w) (mount x' y t d n w) := by
  intro i l
  rw [mount,mount,shift,shift,Bridge.join,Bridge.join,if_pos (by omega),if_pos (by omega)]

theorem east (x y : Row) (t d n : Nat) (w : Nat → Bool) (i : Int)
    (h : -displacement t n<i) :
    mount x y t d n w i=x (displacement t n+i-port d) := by
  rw [mount,shift,Bridge.join,if_neg (by omega)]

theorem finite {b : Int} (h : Contact x y t d q) (n : Nat) (w : Nat → Bool)
    (l : ∀i : Int,b<i → x i=false) :
    (∀i : Int,i≤ -28*↑t → mount x y t d n w i=Carrier.background i) ∧
    (∀i : Int,max 0 (port d+b)-displacement t n<i → mount x y t d n w i=false) := by
  refine ⟨Bridge.Bank.west (load h n w),?_⟩
  intro i z
  rw [east _ _ _ _ _ _ _ (by omega),l _ (by omega)]

end Rule30.WriteChain.Bank.Link
