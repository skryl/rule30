import Rule30.TransitCatalog
import Rule30.Plan.Packed

/-!
The order-11 recurrence starting from 1 has a 1,839-state cycle.
At multiples of 11 it visits every nine-bit word. The same cycle
certifies a complete exterior return with a flip over any prescribed
nine-bit prefix.
-/
namespace Rule30.Transit.Nine
open Arithmetic Plan.Packed

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

private def cycle : Nat := 0x7fe490ede627073f3939d9cc217bd295ad4637053f593438f9e4277b3285af46570d3e39043f7932d862f065f0c816fd123db944377889eeca61b02806ff125db4c560d015fd4956d5155d54d5635055f548d6e3105df4c8e1e7cb2187c097ed263b045f7488eee6670b3e84af6a51b5c54f56550d5e34b8e9e6cb16831f824077f32587408fee4a76b3185c0cfe127db2287af2a5ab468f1e5cb4e8e6e71083ef912dda22bba99ac2a06bf193c3979d2cda147d7233b8440f7e5275b3458f4137d8941d7cd215bd44d76330580c017fd24db628bae9a6c7173d3959d4237b899ec260700801

def stream (i : Nat) : Bool := cycle.testBit (i%1839)

private def table : Nat := 0x16eef8af07a360c44530e759f66cf306812ac0890ba757ae24e8aa06d0c24ff32d14265cb714d50649c680635cc5102f0456820c0f08bb048a347d87421e6b042059278b441ad826d88c4c99349c40a8ac0db4b903425a9e6c80c84988b4ed12481c974f02d47e87818a139af1ae078030893879c8c346a9fc54a804670613085f90d9953682c0b89486d4dc51f013050194ab12943e7d113a5a516678f406aa86154609ce2ee774748aa67e50001011020082aa0186927aca5880448051549054543b0a9ade02c8980701e5c07a5160d76963a9781b32c4068018122f277cbe8cb9fa5082197b340689d986c22e0ec8c91509f0bc591b61c43f8e11ba1c02405a12b1c8400b51c41304d4930f69ac0d8041a91b809816a0d0b69752b29f10e4809899ca8214c4e13967a4f8243424c28cc529d43340e0d580aa7e3e01189a2b6e4417e951467482e982266258920899a85949d8061b4759318f27da1f02529d7f61009fb3e4209886c9d500a4e82a01c33a4ca358884bc1713710741c0b8138dd0126a81bc781ef07c110993a6292dd1837f2335c915c1a426c7c86e016ad01c91d35001cb63571142484b92d1e6990eb9b80fafb92ab463864b87f8e336e2ce5b050258704488e12033dcb59c50b04601d1160da3e8d18d30885f0a1cfe198fe0f017a7b8bc475b4c03658c0231a5da360f520f03e03ed28171da8acaa36703ab680aa25298204f634a032a0810b183ea9051425b25455c3302943064a4cb6b2922341a1b518473c2b5440d6ec8cfa8c156b28ef178282d00210ba0c433d012372fe614861961ac7f587417710af00683d0fe319af9af0f354c5b2400cf26225217118250199f6328869193aa0c011d6913d39272c15876560218262ae35a4402685a0ea0b1470253c42f018d8408c17ca2b7729c5bccc0a2250a10c7864320cb9853692a2664b814f924300912070d248e6eb2914e3a1890a80f657c000b8

def time (j : Nat) : Nat := (table >>> (11*j)) &&& 2047

private theorem updates : ∀ i : Fin 1839,
    stream (i.val+11) = (stream i.val ^^ (stream (i.val+1) || stream (i.val+2))) :=
  by decide +kernel

private theorem reads : ∀ j : Fin 512, time j.val < 1839 ∧ ∀ i : Fin 9,
    stream (i.val + time j.val*11) = j.val.testBit i.val :=
  by decide +kernel

theorem found (x : X) :
    ∃ t, t < 1839 ∧ ∀ i, i < 9 → stream (i+t*11) = x.val i := by
  let j : Fin 512 := ⟨pack x.val 9,pack_lt _ _⟩
  refine ⟨time j.val,(reads j).1,fun i hi => ?_⟩
  exact ((reads j).2 ⟨i,hi⟩).trans (by simp [j,pack_bit,hi])

private theorem per (i : Nat) : stream i = stream (i%1839) := by
  unfold stream
  rw [Nat.mod_mod]

theorem wave : Wave stream 11 := by
  intro i
  have a (j : Nat) : stream (i+j) = stream (i%1839+j) := by
    unfold stream
    rw [Nat.mod_add_mod]
  rw [a 11,a 1,a 2,per i]
  exact updates ⟨_,Nat.mod_lt _ (by decide)⟩

theorem states (x : X) : ∃ t, t < 1839 ∧ Near 9 x (steps (cut stream 3685) t) := by
  obtain ⟨t,h,e⟩ := found x
  refine ⟨t,h,fun i hi => ?_⟩
  rw [wave.inside _ _ _ (by omega),e i hi]

theorem ring (x : X) : Nonempty (Ring 9 x) := by
  refine ⟨⟨stream,11,1839,by decide,per,fun i _ => wave i,?_,?_⟩⟩
  · intro j hj
    obtain ⟨t,_,q⟩ := found x
    let u := (t+(1839-j)*836)%1839
    refine ⟨u,Nat.mod_lt _ (by decide),fun i hi => ?_⟩
    rw [← q i hi]
    unfold stream
    have e : (j+i+u*11)%1839=(i+t*11)%1839 := by unfold u; omega
    rw [e]
  · exact ⟨0,by decide,by decide +kernel⟩

theorem flips (x : X) : Flip 9 x := (ring x).elim Ring.flip

end Rule30.Transit.Nine
