import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchMachineSlots
import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchNext

/-! Two independently addressed reads on the same moving
registers. The first address is nonlinear and the second
is a stored result at a known earlier tick. The return
operation also consumes the board's earlier Toffoli output. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Machine
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


def state (x : Row) (m : Nat) : Machine :=
  let b := cell x (8192*m)
  ⟨b (-34),b (-35),b (-36),b (-37),b (-38)⟩

def key (x : Row) (m : Nat) := cell x (8192*m+1) (-35)
def control (x : Row) (m : Nat) := cell x (8192*m+194) (-37)

structure Visit (x : Row) (m : Nat) (r : Machine) : Prop where
  actual : state x m=r
  form : key x m=r.address
  toffoli : control x m=r.source
  nonlinear : cell x (8192*m+278) (-38)=(r.w ^^ select (r.g && r.z) r.u r.v)
  writeU : cell x (8192*m+652) (-36)=(r.u ^^ key x m)
  writeV : cell x (8192*m+652) (-37)=(r.v ^^ !key x m)
  read : cell x (8192*m+988) (-38)=(r.w ^^ select (key x m) r.u r.v)
  stored : state x (m+1)=r.next
  reused : (state x (m+1)).w=(r.w ^^ !(!r.z && control x m))

variable {x : Row} {v : State} {m : Nat} {r : Machine}

theorem pins (r : Machine) :
    r.data.testBit 4=r.g ∧ r.data.testBit 3=r.z ∧ r.data.testBit 2=r.u ∧
    r.data.testBit 1=r.v ∧ r.data.testBit 0=r.w := by
  rcases r with ⟨g,z,u,v,w⟩
  decide +revert +kernel

theorem decode (h : Suffix x (8192*m) (-38) r.data) : state x m=r := by
  obtain ⟨a,b,c,d,e⟩ := pins r
  exact (show ∀g z u v w s,g=s.g → z=s.z → u=s.u → v=s.v → w=s.w →
    (⟨g,z,u,v,w⟩:Machine)=s by rintro _ _ _ _ _ ⟨_,_,_,_,_⟩ rfl rfl rfl rfl rfl;rfl)
    _ _ _ _ _ r ((h 4).trans a) ((h 3).trans b) ((h 2).trans c)
    ((h 1).trans d) ((h 0).trans e)

theorem live (h : Suffix x 0 (-35) (bits false false false true false v)) (m : Nat) :
    Suffix x (8192*m) (-38) (state x m).data := by
  have f : registers x m=seq false false false true false v m := by
    rw [registers,(readState h m).1,(readState h m).2]
  have a := recurring h m
  rw [←f] at a
  exact more (more (more a))

theorem once (h : Suffix x (8192*m) (-38) r.data) : Visit x m r := by
  have s := decode h
  have one : key x m=r.address := by
    have a : cell x (8192*m) (-33)=false :=
      (h 5).trans (show r.data.testBit 5=false by
        clear h s;rcases r with ⟨g,z,u,v,w⟩;decide +revert +kernel)
    rw [key,update,show (-35:Int)+2= -33 by decide,a,Bool.or_false,←s]
    rfl
  have y : state x (m+1)=r.next := by
    apply decode
    rw [Nat.mul_succ,←simulate]
    exact h.after 8192
  obtain ⟨u,v,a,b,c⟩ := slots r
  refine ⟨s,one,((h.after 194) 1).trans u,((h.after 278) 0).trans v,
    ?_,?_,?_,y,?_⟩
  · rw [one];exact ((h.after 652) 2).trans a
  · rw [one];exact ((h.after 652) 1).trans b
  · rw [one];exact ((h.after 988) 0).trans c
  rw [y,show control x m=r.source from ((h.after 194) 1).trans u]
  rfl

theorem forever (h : Suffix x 0 (-35) (bits false false false true false v)) (m : Nat) :
    Visit x m (state x m) := once (live h m)

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Machine
