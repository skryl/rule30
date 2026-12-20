import Rule30.GridRevisitClockRailBeatSwitch

/-!
A stationary NAND receiver. Observe the first 101, starting the
watch at time zero. If both inputs are high the same column keeps
beating forever. Otherwise the time encodes the first input and
the data cell at +4 gives the complement of the second.
-/
namespace Rule30.Grid.Revisit.ClockRail.Beat.Switch
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open LampStop.Quint
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8200

variable {x : Tape} {n i k t : Nat} {r : Digit.D} {b : Bool}
variable {a c : Bool} {m : Nat}

def send (m : Nat) := row (m+1)
def arrive (m : Nat) (a : Bool) := 368+180*m+12*a.toNat

theorem feed (m u : Nat) (a b : Bool) :
    drop (steps (snapshot (row m a b) (60*m+127+u)) 4) (u+132)=stock := by
  funext j
  rw [drop,view _ _ _ _ (by omega),
    show ((↑(60*m+127+u:Nat):Int)+↑(4:Nat)-↑(u+132+j:Nat))=60*↑m-1-↑j by omega]
  have z : Rule30.run (row m a b) 4 (60*↑m-1-↑j)=Rule30.run blank 4 (60*↑m-1-↑j) := by
    apply light_cone
    intro i l e
    rw [row,if_neg (by omega),if_neg (by omega)]
  have v : ∀i : Fin 60, (word 4).testBit ((25+i.val)%60)=bits.testBit i.val := by
    decide +kernel
  rw [z,runBlank,field,stock,Stage.periodic,
    show ((24-(60*(↑m:Int)-1-↑j))%60).toNat=(25+j%60)%60 by omega]
  exact v ⟨j%60,by omega⟩

theorem active (m : Nat) (h : (a && b)=false) :
    Station (send m a b) (60*(m+1)+127) 132 4 (m+1) (15+a.toNat) := by
  refine ⟨?_,by omega,by omega⟩
  intro u
  exact ⟨by omega,⟨3,digit a,b,by cases a <;> rfl,boot h (window _ _ _ _)⟩,feed _ _ _ _⟩

theorem arrival (m : Nat) (a : Bool) :
    due 4 (m+1) (15+a.toNat)=arrive m a := by unfold due arrive;omega

theorem first (m : Nat) (h : (a && b)=false) :
    Meter.First (send m a b) (arrive m a) := arrival m a ▸ (active m h).first

theorem output (m : Nat) (h : (a && b)=false) :
    Rule30.run (send m a b) (arrive m a) 4=(!b) := by
  rw [←arrival]
  exact ((active m h).dataAt (fun u => boot h (window (m+1) u a b))
    (by cases a <;> rfl)).trans (by cases b <;> rfl)

theorem nand (m : Nat) (a b : Bool) : (∃t,sees (send m a b) t) ↔ (a && b)=false := by
  constructor
  · rintro ⟨t,g⟩
    by_cases z:(a && b)=false
    · exact z
    exfalso
    have p : a=true ∧ b=true := by simpa using z
    rw [p.1,p.2,send,off] at g
    exact never t g
  intro h
  exact ⟨_,(first m h).1⟩

theorem oneBit (m : Nat) (a : Bool) : (∃t,sees (send m a true) t) ↔ a=false := by
  simp [nand]

theorem direct (m : Nat) (b : Bool) :
    Meter.First (send m false b) (368+180*m) ∧
    Rule30.run (send m false b) (368+180*m) 4=(!b) :=
  ⟨first (a:=false) (b:=b) m rfl,output (a:=false) (b:=b) m rfl⟩

end Rule30.Grid.Revisit.ClockRail.Beat.Switch
