import Rule30.BobbinRelayRailTwinStageTurnGatedParityPaired
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleWideCommon
import Rule30.CouplerStripeIgnitionInverse

/-!
Each rear terminal and receiver phase has a short predecessor with a ten-site
inverse Gate. Forward checks validate it on the whole infinite half-line.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Number of inverse ticks, westernmost differing ray and the first 160 bits. -/
structure Entry where
  lag : Nat
  ray : Nat
  bits : Nat

def entry : Bool → Bool → Bool → Entry
  | false,false,false => ⟨35,64,0xaaaaaaaaaaaaaaaaaaaaaaab1d242d5b4c96af50⟩
  | false,false,true => ⟨29,47,0x55555555555555555555555555558e8b838e8b63⟩
  | false,true,false => ⟨27,46,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaac75e979714b2⟩
  | false,true,true => ⟨29,51,0x5555555555555555555555555558f0d915a39674⟩
  | true,false,false => ⟨15,52,0xaaaaaaaaaaaaaaaaaaaaaaaaaab1e67694cdba16⟩
  | true,false,true => ⟨15,47,0x55555555555555555555555555558e8c94cdba16⟩
  | true,true,false => ⟨34,51,0x5555555555555555555555555558f3db2e867ed3⟩
  | true,true,true => ⟨33,47,0x55555555555555555555555555558ebbd19b813d⟩

def target (p : Bool) :=
  if p then 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaa0882bf5171df
  else 0x555555555555555555555555555556ecbf5171df

def tape (e : Entry) : Tape := fun i =>
  if i≤e.ray then e.bits.testBit i else stripe (odd (e.ray+1)) i

def code (b c p : Bool) := (residual b c).take (entry b c p).lag

theorem limits (b c p : Bool) :
    let e := entry b c p
    15≤e.lag ∧ e.lag≤35 ∧ 46≤e.ray ∧ e.ray≤64 ∧
    (code b c p).length=e.lag ∧ (odd (e.ray+1) ^^ odd e.lag)=p := by
  cases b <;> cases c <;> cases p <;> decide +kernel

theorem before (b c p : Bool) :
    ∀i<160,tape (entry b c p) i=(entry b c p).bits.testBit i := by
  have q : ∀i : Fin 160,tape (entry b c p) i.val=(entry b c p).bits.testBit i.val := by
    cases b <;> cases c <;> cases p <;> decide +kernel
  exact fun i h => q ⟨i,h⟩

theorem after (p : Bool) : ∀i<160,strip p i=(target p).testBit i := by
  have q : ∀i : Fin 160,strip p i.val=(target p).testBit i.val := by
    cases p <;> decide +kernel
  exact fun i h => q ⟨i,h⟩

theorem validate (b c p : Bool) :
    Repeat.manyBits (code b c p) (entry b c p).bits%2^160=target p%2^160 := by
  cases b <;> cases c <;> cases p <;> decide +kernel

theorem maps (b c p : Bool) :
    fillTrace (code b c p) (tape (entry b c p))=strip p := by
  funext i
  by_cases h : i<160
  · rw [fillLocalMany (before b c p) _ _ h,Repeat.many_ok,after p _ h]
    have z := congrArg (fun v : Nat => v.testBit i) (validate b c p)
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and] using z
  obtain ⟨_,l,_,m,r,g⟩ := limits b c p
  have u : Parity.tail (tape (entry b c p)) ((entry b c p).ray+1)
      (odd ((entry b c p).ray+1)) := by
    intro j v
    rw [tape,if_neg (by omega)]
  rw [far u _ _ (by omega),r,g,show strip p i=stripe p i from outside _ _ _ (by omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
