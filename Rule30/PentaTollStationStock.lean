import Rule30.PentaTollStationFixed

/-! Every card in the initial row is low. The row is common
to all instances of the fixed interpreter, including its finite
central word and its entire western periodic tail. -/
namespace Rule30.Penta.Toll.Station
open DoubleRelay.Bobbin
set_option Elab.async false

namespace Driver
variable {Q : Type} (u : Driver Q)

def roster : Cards := fun k => ⟨u.mode (k/u.D) (k%u.D),u.dest (k/u.D) (k%u.D),false⟩

theorem rosterAt (j h : Nat) (l : h<u.D) :
    u.roster (u.D*j+h)=⟨u.mode j h,u.dest j h,false⟩ := by
  rw [roster,(u.index j h l).1,(u.index j h l).2]

theorem ordinaryRun : Runs (prog u.roster) 0 (data u.roster (u.vals (fun _ => false))) := by
  intro k
  change Carries (u.roster (0+k)).slot _ (data u.cards (u.vals (fun _ => false)) (k+1))
  rw [Nat.zero_add,←u.next]
  apply Card.ordinary (c:=u.roster k) (p:=u.vals (fun _ => false) k)
  simp [roster,Mode.pin,vals]

theorem repeats : Repeats (prog u.roster) 0 (u.D*u.c.size) := by
  refine ⟨u.repeated.1,?_⟩
  intro k _
  obtain ⟨j,h,rfl,l⟩ := u.splitTurn k
  rw [prog,prog,show u.D*j+h+u.D*u.c.size=u.D*(j+u.c.size)+h by rw [Nat.mul_add];omega,
    u.rosterAt _ _ l,u.rosterAt _ _ l,u.phaseMode,u.phaseDest]

def bundle := Toll.code (prog u.roster) 0 (u.D*u.c.size) 0 (fun _ => 0)
def board := u.bundle.row []

theorem assembled : u.board=Toll.row (prog u.roster) 0 := by
  have e := u.repeats.built u.ordinaryRun (fun _ => 0) []
  have q : data u.roster (u.vals (fun _ => false)) 0=0 := u.zero _
  rw [q] at e
  exact e

theorem loaded : Ready u.board (prog u.roster) 0 (data u.roster (u.vals u.stream) 0) := by
  have q : data u.roster (u.vals u.stream) 0=0 := u.zero _
  rw [u.assembled,q]
  exact Toll.seed _ _

theorem independent (s : Two.Config Q) : u.board={u with s:=s}.board := rfl

end Driver

def template : Driver (Fin Universal.size) :=
  ⟨Universal.program,Pitch.fixed,Pitch.dummy,⟨Universal.entry,0,0⟩⟩

def uniform : Row := template.board

theorem stock (p : Two.CM.Table) (σ : Two.CM.State) : (machine p σ).board=uniform :=
  (machine p σ).independent template.s

end Rule30.Penta.Toll.Station
