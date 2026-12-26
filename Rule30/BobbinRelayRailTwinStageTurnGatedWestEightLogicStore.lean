import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicTrio

/-!
Single-site positive inputs at sites 2 and 4 load a product into
the oscillating part of the three-mark register. Pin 3 first holds
the AND after eight ticks. After sixteen it is in the closed band.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def state (x : Bool) := if x then b else c
def patch (u v : Bool) := 2306+4*u.toNat+16*v.toNat
def input (u v : Bool) (tail : Nat) := join 1 17 (patch u v) tail
def raw (u v : Bool) : Band := ⟨(patch u v)%256,512⟩
def entry0 : Band := ⟨215,0x4000000000000000000000000000000040000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000⟩
def entry1 : Band := ⟨87,0x4000000000000000000000000000000040000000000000000000000000000000400000000000000000000000000000004000000000000000000000000⟩
def entry2 : Band := ⟨87,0x2000000000000000000000000000000020000000000000000000000000000000200000000000000000000000000000002000000000000000000⟩
def entry3 : Band := ⟨207,0x40000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000040000000000000000⟩

def entry (u v : Bool) :=
  if u then (if v then entry3 else entry1)
  else if v then entry2 else entry0

theorem enter (u v : Bool) : (raw u v).test three (entry u v)=ones side := by
  cases u <;> cases v <;> decide +kernel

theorem leave (u v : Bool) : (entry u v).test six (state (u && v))=ones side := by
  cases u <;> cases v <;> decide +kernel

theorem projection (u v : Bool) (tail i : Nat) :
    (input u v tail).testBit i=
      if i=2 then u else if i=4 then v else (input false false tail).testBit i := by
  by_cases l : i<17
  · rw [input,input,fixPrefix _ _ _ i l,fixPrefix _ _ _ i l]
    have e : ∀u v,∀i : Fin 17,(patch u v).testBit i.val=
        if i.val=2 then u else if i.val=4 then v else (patch false false).testBit i.val := by
      decide +kernel
    exact e u v ⟨i,l⟩
  rw [if_neg (by omega),if_neg (by omega),
    input,input,suffix _ _ _ _ (by omega),suffix _ _ _ _ (by omega)]

theorem start (u v : Bool) (tail : Nat) : (raw u v).Holds (input u v tail) := by
  have e : input u v tail%2^17=patch u v%2^17 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases h : i<17
    · rw [input,fixPrefix _ _ _ _ h]
    simp [h]
  have l : input u v tail%256=patch u v%256 := by omega
  have h : (input u v tail>>>8)%512=(patch u v>>>8)%512 := by
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
    omega
  refine ⟨l,?_⟩
  rw [h]
  cases u <;> cases v <;> decide +kernel

theorem visible {x : Bool} {w : Nat} (h : (state x).Holds w) :
    w.testBit 3=x := by
  rw [Band.lowBit h _ (by decide)]
  cases x <;> decide +kernel

theorem invert {x : Bool} {w : Nat} (h : (state x).Holds w) :
    (state (!x)).Holds (round w) := by
  cases x
  · exact exchange (m:=.second) h
  · exact exchange (m:=.first) h

theorem initial (u v : Bool) (tail : Nat) :
    (transfer three (input u v tail)).testBit 3=(u && v) ∧
    (state (u && v)).Holds (round (input u v tail)) := by
  have h := Band.drive (enter u v) (start u v tail)
  refine ⟨?_,Band.drive (leave u v) h⟩
  rw [Band.lowBit h _ (by decide)]
  cases u <;> cases v <;> decide +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio
