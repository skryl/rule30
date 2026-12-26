import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchMemory
import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchRun

/-! Express the persistent operation using the actual earlier
command and fixed readout. The next block starts from the
two newly stored values, with no change to the orbit. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


def registers (x : Row) (m : Nat) : State :=
  ⟨cell x (8192*m) (-34),cell x (8192*m) (-35)⟩

def execute (p b e c read : Bool) (v : State) : State :=
  if c then
    if p then ⟨v.g ^^ !b,v.z ^^ e⟩
    else ⟨v.g ^^ (if b then !read else !e),v.z ^^ v.g ^^ (!b && e && read)⟩
  else v

theorem function (p q a b e : Bool) (v : State) :
    act p q a b e v=
    execute p b e (command p q) (e ^^ select (command p q) a b) v := by
  rcases v with ⟨g,z⟩
  decide +revert +kernel

structure Block (x : Row) (m : Nat) (p q a b e : Bool) : Prop where
  round : Round x (8192*m) p q a b e
  stored : registers x (m+1) =
    execute p b e (address x (8192*m)) (answer x (8192*m)) (registers x m)
  held : address x (8192*m)=false → registers x (m+1)=registers x m

variable {x : Row} {p q a b e : Bool} {v : State}

theorem block (h : Suffix x 0 (-35) (bits p q a b e v)) (m : Nat) :
    Block x m p q a b e := by
  have y (k : Nat) : registers x k=seq p q a b e v k := by
    rw [registers,(readState h k).1,(readState h k).2]
  have l : Holds x p q a b e := trim h
  have r := periodic l m
  have u : registers x (m+1)=execute p b e (address x (8192*m))
      (answer x (8192*m)) (registers x m) := by
    rw [r.read,r.control,y,y,seq,function]
  refine ⟨r,u,?_⟩
  intro z
  rw [u,z]
  rfl

theorem reuse (h : Suffix x 0 (-35) (bits false q a true e v)) (m : Nat) :
    let addr := address x (8192*m)
    let out := answer x (8192*m)
    let now := registers x m
    let next := registers x (m+1)
    let later := registers x (m+2)
    next.g=(now.g ^^ (addr && !out)) ∧ next.z=(now.z ^^ (addr && now.g)) ∧
    later.g=now.g ∧ later.z=(now.z ^^ (addr && !out)) := by
  have u := block h m
  have y := block h (m+1)
  have f : address x (8192*(m+1))=address x (8192*m) := by
    rw [y.round.control,u.round.control]
  have d : answer x (8192*(m+1))=answer x (8192*m) := by
    rw [y.round.read,u.round.read,f]
  dsimp only
  rw [y.stored,u.stored,d,f]
  generalize address x (8192*m) = c
  generalize answer x (8192*m) = r
  generalize registers x m = s
  rcases s with ⟨g,z⟩
  cases c <;> cases r <;> cases g <;> cases z <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem writeAgain (h : Suffix x 0 (-35) (bits false false a true false v))
    (m : Nat) :
    Move x (-34) (8192*(m+1)) (8192*(m+1)+1) ∧
    cell x (8192*(m+1)+1) (-35)=(cell x (8192*(m+1)) (-35) ^^
      (cell x (8192*m) (-34) ^^ !answer x (8192*m))) := by
  have f := periodic (show Holds x false false a true false from trim h) m
  have u := (reuse h m).1
  rw [f.control,show command false false=true by decide,Bool.true_and] at u
  have r : Move x (-34) (8192*(m+1)) (8192*(m+1)+1) := by
    apply low
    rw [same]
    exact (pins (reset (show Holds x false false a true false from trim h) (m+1))).out
  have z := r.handed
  dsimp only [registers] at u
  rw [show (-34:Int)-1= -35 by decide,u] at z
  exact ⟨r,z⟩

theorem ongoing (y : Row) (p q a b e : Bool) (v : State) :
    let x := place y p q a b e v
    registers x 0=v ∧ ∀m,Block x m p q a b e := by
  have h : Suffix (place y p q a b e v) 0 (-35) (bits p q a b e v) := Drive.load _ _ _
  refine ⟨?_,block h⟩
  dsimp only
  rw [registers,(readState h 0).1,(readState h 0).2,seq]

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
