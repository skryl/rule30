import Rule30.BobbinRelayRailTwinStageRacePhysical

/-!
The initial layout ends in one literal western period of 713 cells.
The periodic word is identical for every operand and prefix length.
It starts at ray 22 + 2852 k, in a fixed phase.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

def prepared (s : Tape) := Repeat.unscan (pulse.take 5) s

theorem first (p q : Bool) (k : Nat) :
    trace (steps (initial p q k) 5) 22 5=pulse.take 5 ∧
    drop (steps (initial p q k) 5) 22=stock k := by
  let x := initial p q k
  have d := (entry p q k).2
  obtain ⟨a,t⟩ := launch d
  have z : state (steps x 1) 3=hot := by
    change state (push x) (1+2)=hot
    rw [Growth.decode]
    cases p <;> cases q <;> rfl
  have e : state (steps x 1) 22=warm := by
    have c : ∀i<19,drop (steps x 1) 3 i=Renew.Op.flip.word.testBit i := by
      intro i hi
      exact (congrFun d i).trans (if_pos hi)
    rw [show (22:Nat)=3+19 by decide,along,z,sameCarry c]
    decide +kernel
  rw [show (5:Nat)=1+4 by decide,steps_add]
  refine ⟨?_,t⟩
  rw [show (1:Nat)+4=4+1 by decide,Profile.join,a.incoming,reverse_cancel]
  exact congrArg (fun w => pulse.take 4++[w]) e

theorem across (b : Bool) : walk (pulse.take 5) (word b) 713=pulse.take 5 := by
  cases b <;> decide +kernel

variable {x s : Tape} {n : Nat} {b : Bool}

theorem pass (h : trace x n 5=pulse.take 5) (d : drop x n=Rec.concat (word b) 713 s) :
    trace x (n+713) 5=pulse.take 5 ∧ drop x (n+713)=s := by
  obtain ⟨w,e⟩ := Stage.unpack d
  exact ⟨(w.sweep h).trans (across b),e⟩

theorem passFour (h : trace x n 5=pulse.take 5) (d : drop x n=group true s) :
    trace x (n+2852) 5=pulse.take 5 ∧ drop x (n+2852)=s := by
  unfold group at d
  obtain ⟨h,d⟩ := pass h d
  obtain ⟨h,d⟩ := pass (b:=false) h d
  obtain ⟨h,d⟩ := pass h d
  exact pass (b:=false) h d

theorem cross {k : Nat} (h : trace x n 5=pulse.take 5) (d : drop x n=stock k) :
    trace x (n+2852*k) 5=pulse.take 5 ∧ drop x (n+2852*k)=tail := by
  induction k generalizing n with
  | zero => exact ⟨h,d⟩
  | succ k ih =>
    obtain ⟨u,e⟩ := passFour (s:=stock k) h d
    rw [show n+2852*(k+1)=n+2852+2852*k by omega]
    exact ih u e

theorem raw (h : trace (steps x 5) n 5=pulse.take 5) (d : drop (steps x 5) n=s) :
    drop x n=prepared s := by
  rw [prepared,←d,Repeat.before,h,Repeat.unpacked]

theorem literal (p q : Bool) (k : Nat) :
    drop (initial p q k) (22+2852*k)=prepared tail ∧
    Repeats (initial p q k) (22+2852*k) 713 := by
  obtain ⟨h,d⟩ := first p q k
  obtain ⟨u,e⟩ := cross h d
  have z : tail=Rec.concat minus 713 tail := (Stage.fixed (l:=713) minus 1).symm
  obtain ⟨a,c⟩ := pass (b:=false) u (e.trans z)
  exact ⟨raw u e,periodic_from ((raw a c).trans (raw u e).symm)⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race
