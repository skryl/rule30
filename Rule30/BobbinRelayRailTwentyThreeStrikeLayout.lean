import Rule30.BobbinRelayRailTwentyThreeStrikePacket

/-! The four packed rows start from ordinary triggered arrays. Their only boundary input is the two physical converter rays. Port and request are the corresponding literal and its actual toggle. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike.Three
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
theorem setup (a b : Bool) : Block (active 0 (unit a b)) 214 963 (init a b) := by
  have u : ∀a b : Bool,∀i : Fin 963,
      western (active 0 (unit a b)) 214 i.val=(init a b).testBit i.val := by decide +kernel
  exact fun i l => u a b ⟨i,l⟩

theorem input (a : Data) (t : Nat) :
    level (run (active 0 a) t) (214+↑t)=if (t%2==1) then Carry.warm else Carry.hot := by
  have e := Reset.boundary 0 a t
  change run (active 0 a) t (214+↑t)=_ ∧ run (active 0 a) t ((214+1)+↑t)=_ at e
  rw [level,show 214+(t:Int)+1=(214+1)+↑t by omega,e.1,e.2]
  rcases show t%2=0 ∨ t%2=1 by omega with u|u <;> rw [u] <;> rfl

theorem packed (a b : Bool) (t : Nat) :
    Block (run (active 0 (unit a b)) t) (214+↑t) 963 (packet a b t) := by
  induction t with
  | zero =>
    rw [run,Int.natCast_zero,Int.add_zero,packet]
    exact setup _ _
  | succ t ih =>
    rw [run,show 214+↑(t+1:Nat)=(214:Int)+↑t+1 by omega]
    exact (ih.tick (input _ _)).restrict rfl

theorem tap (a b : Bool) (i t : Nat) (l : i≤2) (j : Int) (e : 0≤j) (u : j≤2) :
    sample (active 0 (unit a b)) i t j=(packet a b t).testBit (218+372*i-j.toNat) := by
  have v := packed a b t (218+372*i-j.toNat) (by omega)
  rw [western,show 214+(t:Int)-1-↑(218+372*i-j.toNat:Nat)=pin i+j+↑t by unfold pin;omega] at v
  exact v

theorem literal (a b : Bool) (t i : Nat) (h : i≤2) :
    port (packet a b t) i=pins 0 t (unit a b) i := (tap a b i t h 0 (by decide) (by decide)).symm

theorem physical (a b : Bool) (t i : Nat) (h : i≤2) :
    request (packet a b t) i=toggle (active 0 (unit a b)) i t := by
  rw [toggle,command,tap _ _ _ _ h 1 (by decide) (by decide),
    tap _ _ _ _ h 2 (by decide) (by decide),request]
  rw [show 218+372*i-(1:Int).toNat=217+372*i by omega,
    show 218+372*i-(2:Int).toNat=216+372*i by omega]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike.Three
