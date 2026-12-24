import Rule30.BobbinRelayRailTwentyThreeStrikeCell

/-! The ten cells beginning at the addressed operand identify the full phase and the rotating data bit. Only eight of them are needed by the decoder. The two cells to the east give the current command. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def reference (s : Watch.State) : Row := fun j =>
  (Watch.advance 370 (clock.take s.2.val) (tile s.1)).testBit (4-j).toNat

def key (w : Row) : Nat :=
  (w 0).toNat + 2*((w (-1)).toNat + 2*((w (-2)).toNat + 2*((w (-3)).toNat +
  2*((w (-5)).toNat + 2*((w (-7)).toNat + 2*((w (-8)).toNat + 2*(w (-9)).toNat))))))

def decode (w : Row) : Watch.State :=
  let tab : Nat := 0x4c000b00f0008ac0000000005c00000001c000000000000064000000002000000000200000000000000000000000000000000000000000000001e000000a6700000000015c00001b10000000000098001600000002b02500038028001200001100024d00000092a0c000000054000000000000001a000000006000000000a000000007400000000000000000007c0000000000000000000018000040000021000000000000000000000000000000000000000000b408c040800c000500000
  let v := (tab >>> (6*key w))%64
  (decide (23≤v),⟨v%23,by omega⟩)

def alarm (w : Row) := decide (command w≠command (reference (decode w)))

set_option maxHeartbeats 16000000 in
theorem decoded (s : Watch.State) : decode (reference s)=s := by
  rcases s with ⟨b,d⟩
  cases b <;> revert d <;> decide +kernel

set_option maxHeartbeats 16000000 in
theorem primary (b : Bool) (d : Fin 23) :
    reference (b,d) 0 = (b ^^ reference (false,d) 0) ∧
    command (reference (b,d))=command (reference (false,d)) := by
  cases b <;> revert d <;> decide +kernel

theorem nominal (a : Data) (i t : Nat) (j : Int) (l : -367≤j) (u : j≤4) :
    sample (idle a) i t j=reference (Watch.state (a i) t) j := by
  let k := t/23
  let d := t%23
  have h := ArrayBit.cycle (ArrayBit.load 0 a) k
  have r := Layer.shift h (clock.take d) (Watch.part clocked _)
    (fun z => Watch.part (flips (phase (a z) k)) _)
  have e : (clock.take d).length=d := by
    rw [List.length_take,show clock.length=23 by rfl,Nat.min_eq_left (by unfold d;omega)]
  rw [e] at r
  have w := r.west i (4-j).toNat (by omega)
  rw [←Rule30.run_add,show 23*k+d=t by unfold k d;omega,western,
    show (0:Int)+↑(23*k:Nat)+↑d-372*↑i-1-↑(4-j).toNat=pin i+j+↑t by
      unfold pin d k;omega] at w
  exact w

theorem normal (a : Data) (i t : Nat) :
    command (sample (idle a) i t)=command (reference (Watch.state (a i) t)) := by
  rw [command,command,nominal _ _ _ 1 (by decide) (by decide),nominal _ _ _ 2 (by decide) (by decide)]

theorem intact.read {x : Row} {a : Data} {i t : Nat}
    (e : ∀j≤0,x j=idle a j) (prior : ∀u<t,intact x a i u) :
    decode (sample x i t)=Watch.state (a i) t := by
  have p : ∀j, -9≤j → j≤0 → sample x i t j=reference (Watch.state (a i) t) j :=
    fun j l u => (shield e prior j u).trans (nominal a i t j (by omega) (by omega))
  have h : key (sample x i t)=key (reference (Watch.state (a i) t)) := by
    unfold key
    simp only [p 0 (by decide) (by decide),p (-1) (by decide) (by decide),
      p (-2) (by decide) (by decide),p (-3) (by decide) (by decide),
      p (-5) (by decide) (by decide),p (-7) (by decide) (by decide),
      p (-8) (by decide) (by decide),p (-9) (by decide) (by decide)]
  exact Eq.trans (show decode (sample x i t)=decode (reference (Watch.state (a i) t)) by
    simp only [decode,h]) (decoded _)

theorem detects {x : Row} {a : Data} {i t : Nat}
    (e : ∀j≤0,x j=idle a j) (prior : ∀u<t,intact x a i u) :
    alarm (sample x i t)=true ↔ ¬intact x a i t := by
  rw [alarm,decide_eq_true_eq,intact.read e prior,intact,normal]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
