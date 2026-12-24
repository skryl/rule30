import Rule30.CouplerStripeBankPinExample
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankShieldRepeat

/-! A finite program hands its last target to a clock rank. Only the untriggered boundary trace and the scheduled arrival time enter the western encoding. -/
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

def port (d : Nat) : Int := 2*↑d-7

def wire (x : Row) (d t : Nat) : Bits :=
  (ray x t (8-2*↑d),ray x t (9-2*↑d))

theorem leads (x : Row) (d t : Nat) : line x (port d) t=wire x d t := by
  rw [line,Bridge.pair,shift,shift,site,site,wire,ray,Stripe.offset,Stripe.offset]
  unfold port
  congr 2 <;> omega

/-- The reference row knows the program and has no address packet. -/
def Ready (x y : Row) (u : Nat) : Prop :=
  (∀t<u,∀i : Int,i<10 → ray x t i=ray y t i) ∧
  (∀i : Int,i<8 → ray x u i=ray y u i)

theorem prior {x y : Row} {u : Nat} (h : Ready x y u) (d t : Nat) (l : t<u+d) :
    wire x d t=wire y d t := by
  have e (i : Int) (r : i≤9-2*↑d) : ray x t i=ray y t i := by
    by_cases q : t<u
    · exact h.1 t q i (by omega)
    have w := Stripe.cone (a:=i) (m:=1) (t:=t-u) (x:=ray x u) (y:=ray y u)
      (fun j _ z => h.2 j (by omega)) i (by omega) (by omega)
    rwa [←Stripe.rayAdd,←Stripe.rayAdd,Nat.add_sub_of_le (by omega : u≤t)] at w
  rw [wire,wire,e _ (by omega),e _ (by omega)]

structure Contact (x y : Row) (t d : Nat) (z : Bool) : Prop where
  before : ∀i<t, line x (port d) i=wire y d i
  now : line x (port d) t=(z,true)

theorem source {x y : Row} {p : Bits} {xs : List Bits} {u : Nat}
    (h : Ready x y u) (g : Pin.Loaded (ray x u) p xs)
    (m : (compute p xs).1=true) :
    Contact x y (u+elapsed xs []) (elapsed xs []) (compute p xs).2 := by
  have e : Pin.Loaded (ray x u) p (xs++[]) := by simpa using g
  have a := Pin.physical x p xs [] u e
  refine ⟨fun i l => (leads _ _ _).trans (prior h _ _ l),?_⟩
  rw [leads,wire,ray,Stripe.offset,Stripe.offset]
  dsimp only at a
  rw [show (8:Int)-2*↑(elapsed xs [])+↑(u+elapsed xs []:Nat)=↑u-↑(elapsed xs [])+8 by omega,
      show (9:Int)-2*↑(elapsed xs [])+↑(u+elapsed xs []:Nat)=↑u-↑(elapsed xs [])+9 by omega,
      a.1,a.2.1,m]

end Rule30.WriteChain.Bank.Link
