import Rule30.DrumPitchLogicIntakeRelayDates

/-! Place the relay directly after the two independent eastern
admissions. The first front and phase are the literal values at
+54 and +15 respectively. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Relay
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def scene (x : Row) (j : Nat) := Penta.Tern.frame (run x 17) (120+54*j)
def input (x : Row) (j : Nat) := scene x j (-1)
def phaseAt (x : Row) (j : Nat) := scene x j 2
def data (x : Row) (j k : Nat) := Penta.Tern.lamp (scene x j) (6*k+2)
def report (x : Row) (j k : Nat) := Penta.Tern.lamp (scene x j) (6*k+3)

theorem coordinates (x : Row) (j k : Nat) :
    input x j=run x (4697+2106*j) (-2161-972*(j:Int)) ∧
    phaseAt x j=run x (4697+2106*j) (-2158-972*(j:Int)) ∧
    data x j k=run x (4783+2106*j+234*k) (-2197-972*(j:Int)-108*(k:Int)) ∧
    report x j k=run x (4822+2106*j+234*k) (-2215-972*(j:Int)-108*(k:Int)) := by
  unfold input phaseAt data report scene Penta.Tern.lamp Penta.Tern.frame
  simp only [Recurrent.translate,←run_add]
  exact ⟨East.sameSite (by omega) (by omega),East.sameSite (by omega) (by omega),
    East.sameSite (by omega) (by omega),East.sameSite (by omega) (by omega)⟩

def Observed (x : Row) (j : Nat) :=
  phaseAt x (j+1)=xor (phaseAt x j) (input x j) ∧
  (∀i,0<i → i<54 → Penta.Tern.pin (scene x j) i=false) ∧
  ∀k,k<9 →
    data x j k=((k==8) && input x j) ∧
    report x j k=((k==0) && input x j && !phaseAt x j)

def payload (u : Data) : Nat → Data
  | 0 => u
  | n+1 => rotate (payload u n)

theorem repeats (u : Data) (n : Nat) : payload u (n+3)=payload u n := by
  rw [payload,payload,payload,cycle]

variable (p : Delay.Schedule) (a c : Bool) (tail : Row)

def source : Pair.Source := ⟨program p,positive p⟩
def row := (source p).row a c tail
def base := (source p).base a c tail
def atSlot (j : Nat) := stepBy (base p a c tail) (120+54*j)
def register (j : Nat) := state p 0 (mk c a) j

theorem put : EdgeTrain.put (EdgeTrain.put (row p false false tail) 15 a) 54 c=row p a c tail := by
  funext i
  by_cases k : i=54
  · subst i;exact ((source p).inputs a c tail).2.symm
  rw [EdgeTrain.put,if_neg k]
  by_cases l : i=15
  · subst i;exact ((source p).inputs a c tail).1.symm
  rw [EdgeTrain.put,if_neg l]
  exact (source p).only false false tail a c i l k

theorem initial : Loaded p 0 (stepBy (base p a c tail) 120) (mk c a) := by
  intro m
  rw [p.first,label,if_pos rfl,(Logic.packet _).1]
  exact ((source p).transfer a c tail m).1

theorem stored (j : Nat) : Loaded p j (atSlot p a c tail j) (register p a c j) := by
  have h := (initial p a c tail).later j
  rw [Nat.zero_add,←stepBy_add] at h
  exact h

theorem panel (j : Nat) : film (atSlot p a c tail j)=scene (row p a c tail) j := by
  rw [atSlot,base,place,←Pair.Source.frameAt]
  rfl

theorem shownAt (j : Nat) :
    Delay.Display (scene (row p a c tail) j) (Delay.visible (p.live j) (register p a c j)) := by
  rw [←panel]
  exact (stored p a c tail j).next.2

theorem pins (j : Nat) :
    input (row p a c tail) j=(p.live j && front (register p a c j)) ∧
    phaseAt (row p a c tail) j=rear (register p a c j) := by
  obtain ⟨l,h,_,_⟩ := shownAt p a c tail j
  exact ⟨l.trans (values _ _).2.2.1,h.trans (values _ _).2.2.2⟩

theorem observed (j : Nat) : Observed (row p a c tail) j := by
  obtain ⟨v,w,z,t⟩ := shownAt p a c tail j
  refine ⟨?_,z,?_⟩
  · rw [(pins p a c tail (j+1)).2,(pins p a c tail j).2,(pins p a c tail j).1]
    rw [register,register,state,Nat.zero_add,(values _ _).2.1]
  intro k l
  have eq : ∀u,∀m : Fin 9,Radix.output Delay.card u m.val=((m.val==8) && front u) ∧
      Radix.flag Delay.card u m.val=((m.val==0) && front u && !rear u) := by decide
  have e := eq (Delay.visible (p.live j) (register p a c j)) ⟨k,l⟩
  rw [input,phaseAt,v,w]
  exact ⟨(t k l).1.trans e.1,(t k l).2.trans e.2⟩

theorem visited {P n : Nat} (h : Through p P (dates P n)) :
    Loaded p (dates P n) (atSlot p a c tail (dates P n)) (payload (mk c a) n) := by
  induction n with
  | zero => exact initial p a c tail
  | succ n ih =>
    have z := leg h
    have l := z.lt
    have r := (ih (h.prefix (by omega))).follow z
    rw [atSlot,←stepBy_add,show 120+54*dates P n+54*(dates P (n+1)-dates P n)=
      120+54*dates P (n+1) by omega] at r
    exact r

theorem received {P n : Nat} (h : Through p P (dates P n)) :
    input (row p a c tail) (dates P n)=front (payload (mk c a) n) ∧
    phaseAt (row p a c tail) (dates P n)=rear (payload (mk c a) n) := by
  have r := (visited p a c tail h).enter ((h _ (Nat.le_refl _)).trans (arrive P n))
  rw [panel] at r
  exact ⟨r.1,r.2.1⟩

theorem periodic (start n : Nat) (hn : 0<n) (cycle : ∀i,start≤i → p.live (i+n)=p.live i) :
    Rotor.Front.Pulse.eventuallyRepeats (row p a c tail) := by
  apply (source p).repeating a c tail 54 start n (by decide) hn
  · intro j l
    change program p (j+n)=program p j
    rw [program,program,show j+n+1=j+1+n by omega,cycle j l,cycle (j+1) (by omega)]
  exact fun j _ => (stored p a c tail j).west

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Relay
