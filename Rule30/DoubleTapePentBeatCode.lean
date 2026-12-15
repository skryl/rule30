import Rule30.DoubleTapePentBeat

/-! The entire early column depends on just the enable bit and this
literal, independently of the packet label and all later commands. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Beat
open Two.Feedback Control Routing.Op
set_option Elab.async false
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def loop (e b : Bool) := if e then Watch.pad (literal b) else literal b
def size (e : Bool) := if e then 10 else 5
def delay (e : Bool) := Flash.elapsed (size e)
def period (e : Bool) := Flash.period (size e)
def drift (e : Bool) := Flash.drift (size e)
private def keys (e b : Bool) := exitCodes++((loop e b).device.tape++commands)
private def extra (e : Bool) := if e then 17 else 47
private def last (e : Bool) := if e then 112722 else 121035356197333

private def code : Bool → Bool → Nat
  | false, false => 0x36314bc309ed7f56fef36b921936c4e71994ed489e9a006541b5efc4804cb537ebe5bf4d923f465c3748d96051c0c3e1ffd735e91683b9563feceb2aa5ebb68a5dc96f9c4368fe92d7bfeee59740021daed6d6f097d11a83a93d0bc50b93eb97ff1502bd46d73033e4da8f7c60b12e235ccbc8f12bc32ed503b2c7c2c587ea6b18ef430cafeb74e69fd3551eb7931fc646dfcfa964dfcba499c7df94d031a486660482519676d4b82b267fdc6e8b1e58827bca0a012771ac780640e9c8e895b9273c05acda354
  | false, true => 0x36314bc309ed7f56fef36b921936c4e71994ed489e9a006541b5efc4804cb537ebe5bf4d923f465c3748d96051c0c3e1ffd735e91683b9563feceb2aa5ebb68a5dc96f9c4368fe92d7bfeee59740021daed6d6f097d11a83a93d0bc50b93eb97ff1000dbe8009027e28e2708ce1c023bb4a43585e4a00fe51c03b14256e3cfda36513b51941985dbf6fd4a8da7d5f3048edb7ff8b554889b681d5b9f48f954bb9a6bf5d0500a50a05115bf091c82d54139f13a68a3facbca482c884e8405fdf89f07c89b4009c
  | true, false => 0x6c62978613dafeadfde6d724326d89ce3329da913d3400ca836bdf8900996a6fd7cb7e9b247e8cb86e91b2c0a38187c3ffae6bd22d0772ac7fd9d6554bd76d14bb92df3886d1fd25af7fddcb2e80043b5dadade12fa23507527a178a1727d72ffe2a057a8dae6067c9b51ef8c171d90a382256b3ccd81cca2750fd8c40bb2d7401033a36061b907ae1dac9a57284da9959aad9cd08837bc9d8ba2d6ea72e4c1cb67784f3ce753dac8753c16b29281e971d2a9ffc7f03cbbc44f9c83cc47267e4ce42a748954b732c027f72c018ecf
  | true, true => 0x6c62978613dafeadfde6d724326d89ce3329da913d3400ca836bdf8900996a6fd7cb7e9b247e8cb86e91b2c0a38187c3ffae6bd22d0772ac7fd9d6554bd76d14bb92df3886d1fd25af7fddcb2e80043b5dadade12fa23507527a178a1727d72ffe2001b7d001204fc51c4e119c28da32bf9054a3f57c57805b149c6aeb3e21435a148c86fcb6304a276c34452a6b4f883efa3e7366257500bbbd1e52c537d9231b63932113818ca4f4bba5edcc49d538eb873bfc94e94c3d7c1216dee97d44d4d9d6fa7f60c64cdc7922d41039234

def lead : Bool → Bool → Nat
  | false, false => 0x19b8641f686f0e1188c289e4d65b56eb1e9ddde11e55fc4a41dc8bd6df9dc305a6b60c06e8c0a396bbe79b74542342b6030bf1f1f635cf75ad399ad1746abd3603c8bed7204617b0b9ac1a85eb6ec722d9e268c4b17dc0d3ebc4abe1a9b77e58ffd6f61130c938cf04da1b059f8e69c7b99a8fed2f42bf1369950c662dc67dae4af50a49
  | false, true => 0x19b8641f686f0e1188c289e4d65b56eb1e9ddde11e55fc4a41dc8bd6df9dc305a6b60c06e8c0a396bbe79b74542342b6030bf1f1f635cf75ad399ad1746abd3603c8bed7204617d0c087add9d950954b7f8f381769269bd05149b2d29f0a10d05805e0e2014938cf04da1b059f8e69c7b99a8fed2f42bf1369950c662dc67dae4af50a49
  | true, false => 0xa1a3403bdcd6700bd786d3afd8853fcd66c741178f8d5f1c49ef4a955cfc6f7c57282b49ed39ea31e68982eb3e95ead7d3a6f76012452afc555c9fa844ba03f7209a9276162f4849379fa2cdc0102afeb4e8a9462996ff60055c404fe3e5342e04abe1a9b77e58ffd6f61130c938cf04da1b059f8e69c7b99a8fed2f42bf1369950c662dc67dae4af50a49
  | true, true => 0xa1a3403bdcd6700bd786d3afd8853fcd66c741178f8d5f1c49ef4a955cfc6f7c57282b49ed39ea31e68982eb3e95ead7d3a6f76012452afc555c9fa844ba03f7209a9276162f4849379fa2cdc010292ab447c33bc12e0af96871bec9c49621c689b2d29f0a10d05805e0e2014938cf04da1b059f8e69c7b99a8fed2f42bf1369950c662dc67dae4af50a49


theorem lengths (e b : Bool) : (loop e b).device.cost=size e ∧
    (loop e b).period=period e ∧ (loop e b).drift=drift e := by
  cases e <;> exact ⟨rfl,rfl,rfl⟩

set_option maxHeartbeats 12000000 in
private theorem valid (e b : Bool) :
    verify (extra e) (last e) (keys e b) (code e b)=true ∧
    trail (code e b) (delay e) (delay e)=lead e b ∧
    extra e+6*(keys e b).length=533 ∧ 6*(keys e b).length≤520 ∧
    13*(keys e b).length=delay e := by decide +revert +kernel

private def finalBit (j : Int) :=
  if j< -7 then stock 0 (j-54) else (110:Nat).testBit (j+7).toNat

private theorem known (e : Bool) (i : Fin (extra e)) :
    finalBit (-↑(extra e)+i.val)=(last e).testBit i.val := by
  decide +revert +kernel

private theorem tail (e : Bool) (y : Row) : Fits (fill (drift e) y) (-↑(extra e)) (extra e) (last e) := by
  intro i hi
  rw [←show finalBit (-↑(extra e)+↑i)=(last e).testBit i from known e ⟨i,hi⟩,finalBit,fill]
  split
  · have b : extra e≤47 := by cases e <;> decide
    rw [Quad.base.raw _ _ _ (by unfold Quad.cells;omega) (by unfold Quad.cells Quad.time;omega),
      show -↑(extra e)+↑i-52-2= -↑(extra e)+↑i-54 by omega]
  rfl

variable {e b : Bool} {x y : Row} {t : Nat}

theorem early (a : Down x ((loop e b).make y)) (l : t<delay e) :
    run x t (-535)=(lead e b).testBit t := by
  have d : LeftEq (shift x (-2)) (Dense.load (keys e b) (fill (drift e) y)) := by
    rw [keys,Five.Device.tape_append,Five.Device.tape_append,←(lengths e b).2.2]
    exact a
  have ok : (keys e b).all Dense.safe=true := by
    rw [keys,List.all_append,List.all_append,exit_safe,(loop e b).device.safe,Pent.safe];rfl
  obtain ⟨check,sample,len,space,r⟩ := valid e b
  have c := column d ok check (tail e y) len space t (by omega)
  change run (fun i => x (i-2)) t (-533)=_ at c
  rw [Recurrent.translate,r,sample] at c
  exact c

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Beat
