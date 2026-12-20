import Rule30.BobbinRelayRailFifteenGrowthBits
import Rule30.BobbinRelayRailFifteenBranchPickFlipBoot

/-!
A literal 630-cell periodic exterior works for *all* returns.
Check 56 cells of boundary and one full period by packed Rule 30
evolution. No time or input parameter occurs in the stock.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth.Repeat
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

def code : Nat :=
  0x74224126204d4ca267ca4f503117c2a2e3fe53b4b11a6da3dd9e407aea6f0614971a81bfa633bf1feb87cbddbee1dfc2c35da135b4b00ef13d5d9e49b08b8f06145e4469bfa5961901eb710580526
def wave630 (i : Nat) := code.testBit (i%630)
def steady := Rec.concat start 42 wave630

theorem periodic : Repeats wave630 0 630 := by
  intro i _;simp [wave630]

theorem checkPeriod : fillTrace (past 28) wave630=steady := by
  let v := code ||| (code <<< 630)
  have front : ∀i : Fin 686,wave630 i.val=v.testBit i.val ∧
      (manyBits (past 28) v).testBit i.val=steady i.val := by
    decide +kernel
  have p : Repeats (fillTrace (past 28) wave630) 56 630 := filled periodic _
  have f : Repeats steady 42 630 := joinRepeats periodic start 42
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases l : i<686
    · rw [fillLocalMany (x:=wave630) (y:=v.testBit) (n:=686)
        (fun j hj => (front ⟨j,hj⟩).1) _ i l,many_ok]
      exact (front ⟨i,l⟩).2
    rw [show i=i-630+630 by omega,p _ (by omega),f _ (by omega),ih _ (by omega)]

theorem fixed : stage steady=steady := by
  unfold stage
  conv => lhs;arg 3;arg 2;rw [←checkPeriod]
  rw [unpacked]
  rfl

theorem always (k : Nat) : plan k steady=steady := by
  induction k with
  | zero => rfl
  | succ k ih => rw [plan,ih,fixed]

def seed (b : Bool) := Flip.init b steady

theorem exterior (b : Bool) : Repeats (seed b) 86 630 :=
  joinRepeats (joinRepeats periodic start 42) _ 44

theorem onlyOne (b v : Bool) : replace (seed b) 28 v=seed v := Flip.initChange b v _

theorem forever (b : Bool) (k : Nat) :
    At (steps (seed b) (28*k)) (44+42*k) (Flip.incoming (toggle b k) (2*k)) ∧
    drop (steps (seed b) (28*k)) (44+42*k)=steady := by
  simpa only [Nat.zero_add] using tick k (by decide : 2≤44) (Flip.boot b steady)
    ((Flip.tail b steady).trans (always k).symm)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth.Repeat
