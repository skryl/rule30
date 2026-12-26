import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchVisit

/-!
An initial register bit uses a signed projection. One independent
positive copy at site 20 controls the first update. All cells
beyond the tested cone are free. The same gate keeps running.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 32000000

def base (x d : Bool) := (if x then 63166 else 65302)+1048576*d.toNat
def initial (x d : Bool) (z : Nat) := join 1 54 (base x d) z

theorem projection (x d : Bool) (z i : Nat) :
    (initial x d z).testBit i=
      if i=3 ∨ i=5 ∨ i=7 then x else if i=8 ∨ i=11 then !x else if i=20 then d
      else (initial false false z).testBit i := by
  by_cases l : i<54
  · rw [initial,initial,fixPrefix _ _ _ i l,fixPrefix _ _ _ i l]
    have e : ∀x d,∀i : Fin 54,(base x d).testBit i.val=
        if i.val=3 ∨ i.val=5 ∨ i.val=7 then x else if i.val=8 ∨ i.val=11 then !x
        else if i.val=20 then d else (base false false).testBit i.val := by decide +kernel
    exact e x d ⟨i,l⟩
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),
    initial,initial,suffix _ _ _ _ (by omega),suffix _ _ _ _ (by omega)]

theorem sameBand {w y : Nat} {s : Band} (h : SameLow 17 w y) (e : s.Holds y) :
    s.Holds w := by
  have a : w%2^17=y%2^17 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases g : i<17
    · rw [h _ g]
    simp [g]
  have l : w%256=y%256 := by omega
  have t : (w>>>8)%512=(y>>>8)%512 := by
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
    omega
  rw [Band.Holds,l,t]
  exact e

theorem sampleLow {w y : Nat} (h : SameLow 54 w y) : SameLow 12 (sample w) (sample y) :=
  stepLocal two (stepLocal zero (stepLocal zero (stepLocal two (stepLocal seven (stepLocal two h)))))

theorem armedBase (x d : Bool) (z : Nat) : (state x).Holds (initial x d z) := by
  apply sameBand (y:=base x d) (fun i l => fixPrefix 54 _ _ i (by omega))
  unfold Band.Holds
  cases x <;> cases d <;> decide +kernel

theorem started (x d : Bool) (z : Nat) : armed (initial x d z) := by
  rw [armed,visible (armedBase x d z)]
  exact armedBase x d z

theorem readings (x d : Bool) (z : Nat) :
    signals (initial x d z) 0=(x,false,d) := by
  have g := sampleLow (w:=initial x d z) (y:=base x d) (fixPrefix _ _ _)
  rw [mirror,register,triple,g 0 (by decide),g 8 (by decide),g 11 (by decide)]
  cases x <;> cases d <;> decide +kernel

theorem use (x d : Bool) (z : Nat) :
    let r := row (initial x d z)
    r 3=x ∧ r 20=d ∧
    Rule30.run r 48 (-6)=x ∧ Rule30.run r 48 2=false ∧ Rule30.run r 48 5=d ∧
    Rule30.run r 64 (-3)=(!x && d) ∧ Rule30.run r 128 (-13)=(!x && d) := by
  have a := readings x d z
  simp only [signals,Prod.mk.injEq] at a
  have f := autonomous (started x d z) 0
  have q := (projection x d z 20).trans (show _=d by simp)
  have b : pin (initial x d z) 8 5=(!x && d) := by
    rw [show 8=16*0+8 from rfl,f.2.1,action,a.1,a.2.1,a.2.2,Bool.false_or]
  exact ⟨f.1.symm.trans a.1,(field _ 0 20).trans q,a.1,a.2.1,a.2.2,b,f.2.2.trans b⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch
