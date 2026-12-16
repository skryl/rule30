import Rule30.PentaTollEyePrefix

/-! The receiver starts with a 312-bit face. Both incoming
labels leave the same cell available for the new bit. -/
namespace Rule30.Penta.Toll.Eye
open Rule30.HiddenTile
open Holly.Home (wait cover size)
open Rotor.Front.Pair.Compass (bit)
open Plan.Packed (join)
open Rule30.Packet (evolve)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

def delay (q : Bool) : Holly.Value := if q then 6 else 5
def face := 0xfd1bc9b4912b3395f6c8b8f3a3a7f19d98f14546622751e64304336f3c5756455954dff216274
def calm := 0x2ae6a71b3c5974337852f5a547570fd1bc9b4912b3395f6c8b8f3a3a7f19d98f14546622751e64304336f3c5756455954dff216274
def edges := 0x5b3330ec360ce66e58d5b3398d9839566ecccccd8cc0d8d8db36cd66e63b336e60e55b3398395b358ce5b3399999958cc3980ccc3b998eccce66cc
def clock (t : Nat) := edges >>> (2*t)
def gap (q : Bool) := 87-wait (delay q)
def jam (q : Bool) := join 1 312 (evolve calm (wait (delay q))) (cover (delay q))
def center (q : Bool) := evolve (jam q) (gap q)
def first (q : Bool) := if q then 0x20040800000040010800000000021002000200400004800400100010830300010003030201009090909501000008012101000000404240c0c0008800d0c080402424212464e4a4448afafafaf5cd8d488c2fefefefd716352630e7d7e7d73efafefae7fffffffda32302230abababab58d8d088c2bebebebd736352230bfbfbfbf5c58d498c39f5f9f5cfbebfbeb9 else 0x2524610404a48c248d1c958c91cfafcfae7df5fdf5cffffffffb46460446157575756b1b1a111857d7d7d7ae6c6a44617f7f7f7e81a18921868e4ac648e7d7e7d73efafefae7fffffffda32302230a3a3a3a358d85088409c9c9c9d726052200363636364808090903931291105f5f5f5f2060624861b392b1122fefefefd716352630e7d7e7d73efafefae7fffffffda32302230abababab58d8d088c2bebebebd736352230bfbfbfbf5c58d498c39f5f9f5cfbebfbeb9

theorem schedule (q : Bool) : wait (delay q)+gap q=87 ∧ wait (delay q)≤54 := by
  cases q <;> decide

theorem prior (q : Bool) :
    test 279 (center q) (gap q) (312+Holly.Home.size (delay q)) (jam q) 4294967295 (first q)=true := by
  cases q <;> decide +kernel

theorem same : ∀t : Fin 54,∀r : Fin 2,(evolve calm t.val).testBit (312+r.val)=
    bit (93+11*t.val+r.val) := by decide +kernel

theorem before : ∀t : Fin 54,∀r : Fin 2,(evolve calm t.val).testBit r.val=
    (clock t.val).testBit r.val := by decide +kernel

theorem boundary : ∀q : Bool,∀u : Fin 87,u.val<gap q → ∀r : Fin 2,
    (evolve (jam q) u.val).testBit r.val=(clock (wait (delay q)+u.val)).testBit r.val := by
  decide +kernel

end Rule30.Penta.Toll.Eye
