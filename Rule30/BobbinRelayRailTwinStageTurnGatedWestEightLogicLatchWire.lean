import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchStart

/-!
Four independent positive literal sites supply two operands for
the first AND and a new bit for each of two consecutive register
operations. After preparation the launch row is never changed.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Wire
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 32000000

def patch (u v d e : Bool) :=
  35464939778+4*u.toNat+16*v.toNat+131072*d.toNat+4294967296*e.toNat
def input (u v d e : Bool) (z : Nat) := join 1 180 (patch u v d e) z

theorem projection (u v d e : Bool) (z i : Nat) :
    (input u v d e z).testBit i=
      if i=2 then u else if i=4 then v else if i=17 then d else if i=32 then e
      else (input false false false false z).testBit i := by
  by_cases l : i<180
  · rw [input,input,fixPrefix _ _ _ i l,fixPrefix _ _ _ i l]
    have a : ∀u v d e,∀i : Fin 180,(patch u v d e).testBit i.val=
        if i.val=2 then u else if i.val=4 then v else if i.val=17 then d else if i.val=32 then e
        else (patch false false false false).testBit i.val := by decide +kernel
    exact a u v d e ⟨i,l⟩
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    input,input,suffix _ _ _ _ (by omega),suffix _ _ _ _ (by omega)]

theorem localProgram (cs : List Op) {n w y : Nat}
    (h : SameLow (n+7*cs.length) w y) : SameLow n (compute cs w) (compute cs y) := by
  induction cs generalizing w y with
  | nil => exact h
  | cons c cs ih =>
    rw [List.length_cons,show n+7*(cs.length+1)=n+7*cs.length+7 by omega] at h
    exact ih (stepLocal c h)

variable (u v d e : Bool) (z : Nat)

theorem loaded : (state (u && v)).Holds (round (input u v d e z)) := by
  have h : SameLow 31 (input u v d e z) (patch u v d e) :=
    fun i l => fixPrefix 180 _ _ _ (by omega)
  apply sameBand (stepLocal six (stepLocal three h))
  unfold Band.Holds
  cases u <;> cases v <;> cases d <;> cases e <;> decide +kernel

theorem first :
    triple (sample (round (input u v d e z)))=
      ((u && v),(!(u && v) && d),((u && v) && d)) := by
  have h : SameLow 68 (input u v d e z) (patch u v d e) :=
    fun i l => fixPrefix 180 _ _ _ (by omega)
  have g := sampleLow (w:=round (input u v d e z)) (y:=round (patch u v d e))
    (stepLocal six (stepLocal three h))
  rw [triple,g 0 (by decide),g 8 (by decide),g 11 (by decide)]
  cases u <;> cases v <;> cases d <;> cases e <;> decide +kernel

def pair (y : Nat) := (y.testBit 0,(y.testBit 8 || y.testBit 11))

theorem second :
    pair (sample (register (round (input u v d e z)) 1))=((!(u && v) && d),e) := by
  have h : SameLow 180 (input u v d e z) (patch u v d e) := fixPrefix _ _ _
  have a : SameLow 166 (round (input u v d e z)) (round (patch u v d e)) :=
    stepLocal six (stepLocal three h)
  have b := localProgram front (n:=124) a
  have c := localProgram back (n:=54) b
  have g : SameLow 12 (sample (register (round (input u v d e z)) 1))
      (sample (register (round (patch u v d e)) 1)) := sampleLow c
  rw [pair,g 0 (by decide),g 8 (by decide),g 11 (by decide)]
  cases u <;> cases v <;> cases d <;> cases e <;> decide +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Wire
