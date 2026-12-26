import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchRelayDualTiming

/-! Attach arbitrarily many independent table requests
after the two recurrent launches. Calibration is for one
chosen launch of the pair. Both launches continue to see
their original entries, and both dispatch into the tape. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Relay.Dual
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


def tape (i a b s : Bool) (us : List Table) :=
  load (panel i a b) 0 (-38) (time 0 s) 2 us

def stride (n : Nat) := 1048576*4^n

variable {x : Row} {u v : Table} {t : Nat}

theorem interval (i a b s : Bool) (us : List Table) :
    Shared (-45) (tape i a b s us) (panel i a b) ∧
    (∀k : Int,k<(-44:Int)-3*↑us.length → tape i a b s us k=false) ∧
    ∀k : Int,0<k → tape i a b s us k=false := by
  have h := compile (panel i a b) 0 (-38) (time 0 s) 2 us
  have q : Shared (-45) (tape i a b s us) (panel i a b) := by
    rw [show (-45:Int)=site (-38) 2-1 by decide];exact h.east
  have z := program (wire i) (data i a b)
  refine ⟨q,fun k l => ?_,fun k l => (q k (by omega)).trans (z.2.1 _ l)⟩
  exact (h.west k (by unfold site;omega)).trans (z.1 _ (by omega))

theorem root (i a b s : Bool) (us : List Table) :
    Suffix (tape i a b s us) 0 (-44) (code (wire i) (data i a b)) := by
  intro k
  rw [start,(interval i a b s us).1 _ (by omega),←start (panel i a b)]
  exact ready i a b k

theorem both (i a b s : Bool) (us : List Table) (m : Nat) (z : Bool) :
    let x := tape i a b s us
    let q := !b ^^ ((z == i) && (a ^^ i))
    Visit x (time m z) (wire i) (data i a b) z ∧
    date x 0 (-38) (time m z) 2=finish m z ∧
    output x 0 (-38) (time m z) 2=q ∧
    output x 0 (-38) (time m z) 3=applyBit (entry x 0 (-38) (time m z) 2) q := by
  have h := root i a b s us
  have c : Visit (tape i a b s us) (time m z) (wire i) (data i a b) z := by
    cases z
    · exact (pairs h m).2
    exact (pairs h m).1
  refine ⟨c,?_,c.done.trans (logic ..),?_⟩
  · rw [dateEq (interval i a b s us).1 (by unfold site;omega),timed]
  rw [c.next h,logic]

theorem repeated (i a b s : Bool) (us : List Table) (m : Nat) :
    let x := tape i a b s us
    let t := stride us.length*m+time 0 s
    let r := !b ^^ ((s == i) && (a ^^ i))
    (∀k (q : k<us.length),entry x 0 (-38) t (2+k)=us[k]) ∧
    output x 0 (-38) t (2+us.length)=runBit r us := by
  let x := tape i a b s us
  let n := us.length
  let t := stride n*m+time 0 s
  have h := root i a b s us
  have z := ((loop h).blocks (by decide) n).times m
  have v : Cycle x ((-44:Int)-3*↑n) (stride n*m) := z
  have p := compile (panel i a b) 0 (-38) (time 0 s) 2 us
  have r : ∀k (q : k<us.length),entry x 0 (-38) t (2+k)=us[k] := by
    intro k q
    unfold t
    rw [rebase,entryEq v (by unfold site n;omega)]
    exact p.table k q
  refine ⟨r,?_⟩
  have q : t=time (4^n*m) s := by
    dsimp only [t,stride,time]
    rw [Nat.mul_zero,Nat.zero_add,Nat.mul_assoc]
  have b₁ := (both i a b s us (4^n*m) s).2.2.1
  rw [←q] at b₁
  exact (execution (high h) (by decide : (-38:Int)+1<0) t 2 us r).trans
    (congrArg (fun u => runBit u us) b₁)

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Relay.Dual
