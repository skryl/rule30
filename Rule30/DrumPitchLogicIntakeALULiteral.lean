import Rule30.DrumPitchLogicIntakeALUWire

/-! The ordinary and single-site versions on a common background.
Only the two independent eastern input sites are initialized. The
program can be arbitrary. An eventually repeating program needs
only an eventually repeating western supply. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.ALU
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def Reading (x : Row) (j : Nat) (u : Data) :=
  run x (4697+12636*j) (-2161-5832*(j:Int))=front u ∧
  run x (4697+12636*j) (-2158-5832*(j:Int))=rear u ∧
  run x (4697+12636*j) (-2156-5832*(j:Int))=status u ∧
  run x (6655+12636*j) (-3061-5832*(j:Int))=front u

def Runs (x : Row) (p : Program) (a c : Bool) :=
  (∀i,Relay.Observed x i) ∧
  ∀j,let u := Logic.state p (mk c a) j
    Reading x j u ∧
    ∀v n,Effect (Relay.edit x (6*j) v) j n (edited p j u v n)

variable (p : Program) (a c : Bool) (tail : Row)

theorem reading (j : Nat) : Reading (row p a c tail) j (register p a c j) := by
  have h := (display p a c tail j).1.1
  have z := (observed p a c tail (6*j)).2.2 8 (by decide)
  have e := z.1
  rw [Relay.input,h.1,show ((8:Nat)==8)=true by decide,Bool.true_and] at e
  simp only [Pins,Relay.scene,Penta.Tern.frame,←run_add] at h
  rw [(Relay.coordinates _ _ _).2.2.1] at e
  exact ⟨(East.sameSite (by omega) (by omega)).trans h.1,
    (East.sameSite (by omega) (by omega)).trans h.2.1,
    (East.sameSite (by omega) (by omega)).trans h.2.2,
    (East.sameSite (by omega) (by omega)).trans e⟩

theorem runs : Runs (row p a c tail) p a c :=
  ⟨observed p a c tail,fun j => ⟨reading p a c tail j,transfer p a c tail j⟩⟩

theorem literal :
    ∃x : Row,(∀i,2533≤i → x i=tail i) ∧
      ∀a c,Runs (EdgeTrain.put (EdgeTrain.put x 15 a) 54 c) p a c := by
  refine ⟨row p false false tail,(source p).exterior false false tail,?_⟩
  intro a c
  rw [put]
  exact runs p a c tail

theorem repeating (start n : Nat) (hn : 0<n) (cycle : ∀j,start≤j → p (j+n)=p j) :
    ∃x : Row,Rotor.Front.Pulse.eventuallyRepeats x ∧ (∀i,2533≤i → x i=tail i) ∧
      ∀a c,Runs (EdgeTrain.put (EdgeTrain.put x 15 a) 54 c) p a c := by
  refine ⟨row p false false tail,periodic p false false tail start n hn cycle,
    (source p).exterior false false tail,?_⟩
  intro a c
  rw [put]
  exact runs p a c tail

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.ALU
