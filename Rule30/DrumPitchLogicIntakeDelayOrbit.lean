import Rule30.DrumPitchLogicIntakeDelaySchedule

/-! Send a computed ternary gate and a chosen phase into the fixed
54-block clock. Every slot has the usual physical observations of
one and the same stop card. Only the command sequence changes. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Delay
open DrumMirror.Rail (Held shifted)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

def scene (x : Row) (j : Nat) := Penta.Tern.frame (run x 17) (448+54*j)
def input (x : Row) (j : Nat) := scene x j (-1)
def phaseAt (x : Row) (j : Nat) := scene x j 2
def data (x : Row) (j k : Nat) := Penta.Tern.lamp (scene x j) (6*k+2)
def report (x : Row) (j k : Nat) := Penta.Tern.lamp (scene x j) (6*k+3)

theorem coordinates (x : Row) (j k : Nat) :
    input x j=run x (17489+2106*j) (-8065-972*(j:Int)) ∧
    phaseAt x j=run x (17489+2106*j) (-8062-972*(j:Int)) ∧
    data x j k=run x (17575+2106*j+234*k) (-8101-972*(j:Int)-108*(k:Int)) ∧
    report x j k=run x (17614+2106*j+234*k) (-8119-972*(j:Int)-108*(k:Int)) := by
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

variable (p : Schedule) (f : Ternary.Gate) (r : Bool)

def loader : Update := fun u => mk (Ternary.applyBit (Ternary.table f) u) r
def script : Supply.Script
  | 0 => slot 2 (loader f r)
  | j+1 => program p j

def source : Pair.Source := ⟨script p f r,by
  intro j
  cases j with
  | zero => rw [script,slotLength (by decide)];decide
  | succ j => exact positive p j⟩

theorem continuation (j m : Nat) :
    Supply.tape (script p f r) (j+1) m=Supply.tape (program p) j m := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih => rw [Supply.tape,Supply.tape,script,ih]

variable (a c d : Bool) (tail : Row)

def row := (Ternary.path f).row (source p f r) a c d tail
def base := (Ternary.path f).base (source p f r) a c d tail
def atSlot (j : Nat) := stepBy (base p f r a c d tail) (448+54*j)
def register (j : Nat) := state p 0 (mk (f a c d) r) j

theorem initial : Loaded p 0 (stepBy (base p f r a c d tail) 448) (mk (f a c d) r) := by
  intro m
  have z := ((Ternary.path f).transfer (source p f r) a c d tail (m+1)).1
  change Held (stepBy (base p f r a c d tail) 408) (Supply.tape (script p f r) 0 (m+1))
    20 (entry (Ternary.output (Ternary.branch (Ternary.table f)) a c d)) at z
  rw [Supply.tape,script,continuation p f r 0] at z
  have t := ((Stage.logic 2 (by decide) (loader f r)).execute
    (ys:=Supply.tape (program p) 0 m) z).1
  rw [←stepBy_add] at t
  rw [p.first,label,if_pos rfl,(Logic.packet _).1]
  change Held _ _ 20 (entry (mk (Ternary.applyBit (Ternary.table f)
    (Ternary.output (Ternary.branch (Ternary.table f)) a c d)) r)) at t
  rw [Ternary.lookup] at t
  exact t

theorem stored (j : Nat) :
    Loaded p j (atSlot p f r a c d tail j) (register p f r a c d j) := by
  have h := (initial p f r a c d tail).later j
  rw [Nat.zero_add,←stepBy_add] at h
  exact h

theorem panel (j : Nat) :
    film (atSlot p f r a c d tail j)=scene (row p f r a c d tail) j := by
  rw [atSlot,base,place,←Fold.frameAt]
  rfl

theorem shownAt (j : Nat) :
    Display (scene (row p f r a c d tail) j) (visible (p.live j) (register p f r a c d j)) := by
  rw [←panel]
  exact (stored p f r a c d tail j).next.2

theorem pins (j : Nat) :
    input (row p f r a c d tail) j=(p.live j && f a c d) ∧
    phaseAt (row p f r a c d tail) j=rear (register p f r a c d j) := by
  obtain ⟨l,h,_,_⟩ := shownAt p f r a c d tail j
  rw [(values _ _).2.2.1,register,front_state,(by decide : ∀x y,front (mk x y)=x)] at l
  exact ⟨l,h.trans (values _ _).2.2.2⟩

theorem observed (j : Nat) : Observed (row p f r a c d tail) j := by
  obtain ⟨v,w,z,t⟩ := shownAt p f r a c d tail j
  refine ⟨?_,z,?_⟩
  · rw [(pins p f r a c d tail (j+1)).2,(pins p f r a c d tail j).2,(pins p f r a c d tail j).1]
    rw [register,register,state,Nat.zero_add,(values _ _).2.1,front_state,
      (by decide : ∀x y,front (mk x y)=x)]
  intro k l
  have eq : ∀u,∀m : Fin 9,Radix.output card u m.val=((m.val==8) && front u) ∧
      Radix.flag card u m.val=((m.val==0) && front u && !rear u) := by decide
  have e := eq (visible (p.live j) (register p f r a c d j)) ⟨k,l⟩
  rw [input,phaseAt,v,w]
  exact ⟨(t k l).1.trans e.1,(t k l).2.trans e.2⟩

theorem periodic (start n : Nat) (hn : 0<n) (cycle : ∀i,start≤i → p.live (i+n)=p.live i) :
    Rotor.Front.Pulse.eventuallyRepeats (row p f r a c d tail) := by
  have same (j m : Nat) (l : start≤j) :
      Supply.tape (program p) (j+n) m=Supply.tape (program p) j m := by
    induction m generalizing j with
    | zero => rfl
    | succ m ih =>
      rw [Supply.tape,Supply.tape,show j+n+1=j+1+n by omega,ih _ (by omega)]
      simp only [program,show j+n+1=j+1+n by omega,cycle j l,cycle (j+1) (by omega)]
  apply Rotor.Front.Pulse.half_period (39*(448+54*(start+n))) (39*(448+54*start)) (57*(54*n))
    (-7-57*↑(448+54*(start+n):Nat)) (by omega)
  intro i l
  let k := i+7+57*↑(448+54*(start+n):Nat)
  have neg : k<0 := by unfold k;omega
  have z := (stored p f r a c d tail (start+n)).west k neg
  have v := (stored p f r a c d tail start).west k neg
  rw [atSlot,base,stepBy,Recurrent.frame,Supply.west,same start _ (Nat.le_refl _)] at z
  rw [atSlot,base,stepBy,Recurrent.frame,Supply.west] at v
  rw [Ruler.frame,Ruler.frame,row,Fold.row,shifted,shifted]
  refine Eq.trans ?_ ((z.trans v.symm).trans ?_)
  · exact East.sameSite (by omega) (by unfold k;omega)
  exact East.sameSite (by omega) (by unfold k;omega)

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Delay
