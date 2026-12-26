import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchMultiplex
import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchExecute

/-! The fixed readout changes the selection of the next
write. Both destinations can contain arbitrary data at
the first launch and retain their physical values across
all later launches. The downstream readout uses the newly
selected register in each cycle. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


variable {x : Row} {t n : Nat} {i : Int} {a : Bool} {v : State}

theorem more (h : Suffix x t i n) :
    Suffix x t (i-1) (push n (cell x t (i-1))) := by
  intro j
  cases j with
  | zero =>
    rw [Int.natCast_zero,Int.add_zero,push,Nat.testBit_zero]
    cases cell x t (i-1)
    · rw [show (2*n+false.toNat)%2=0 by simp]
      rfl
    rw [show (2*n+true.toNat)%2=1 by simp]
    rfl
  | succ j =>
    rw [show i-1+↑(j+1:Nat)=i+↑j by omega,h,push,Nat.testBit_succ,
      show (2*n+(cell x t (i-1)).toNat)/2=n by
        cases cell x t (i-1) <;> simp <;> omega]

def route (x : Row) (m : Nat) := (registers x m).g

structure Routing (x : Row) (m : Nat) (a : Bool) : Prop where
  value : answer x (8192*m)=a
  update : route x (m+1)=(route x m ^^ !answer x (8192*m))
  first : cell x (8192*m+writeAt a) (-36)=
    (cell x (8192*m) (-36) ^^ route x m)
  second : cell x (8192*m+writeAt a) (-37)=
    (cell x (8192*m) (-37) ^^ !route x m)
  read : cell x (8192*m+readAt a) (-38)=
    (cell x (8192*m) (-38) ^^ decoder a (route x m) (registers x m).z
      (cell x (8192*m) (-36)) (cell x (8192*m) (-37)))

theorem dynamic (h : Suffix x 0 (-35) (bits false false a true false v)) (m : Nat) :
    Routing x m a := by
  have y := (block h m).round
  have r := (reuse h m).1
  rw [y.control,show command false false=true by decide,Bool.true_and] at r
  have s : registers x m=seq false false a true false v m := by
    rw [registers,(readState h m).1,(readState h m).2]
  have u := recurring h m
  rw [←s] at u
  let c := cell x (8192*m)
  have z : Suffix x (8192*m) (-38)
      (long a (route x m) (registers x m).z (c (-36)) (c (-37)) (c (-38))) :=
    more (more (more u))
  have l := z.after (writeAt a)
  have w := computedWrite a (route x m) (registers x m).z (c (-36)) (c (-37)) (c (-38))
  refine ⟨?_,r,(l 2).trans w.1,(l 1).trans w.2,((z.after (readAt a)) 0).trans
    (downstream ..)⟩
  rw [y.read,y.control]
  simp [select,command]

theorem nextAddress (h : Suffix x 0 (-35) (bits false false a true false v)) (m : Nat) :
    let t := 8192*(m+1)
    let r := route x m ^^ !answer x (8192*m)
    cell x (t+writeAt a) (-36)=(cell x t (-36) ^^ r) ∧
    cell x (t+writeAt a) (-37)=(cell x t (-37) ^^ !r) ∧
    cell x (t+readAt a) (-38)=(cell x t (-38) ^^
      decoder a r (registers x (m+1)).z (cell x t (-36)) (cell x t (-37))) := by
  have v := dynamic h (m+1)
  dsimp only
  rw [←(dynamic h m).update]
  exact ⟨v.first,v.second,v.read⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
