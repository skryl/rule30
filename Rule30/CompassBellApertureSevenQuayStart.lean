import Rule30.CompassBellApertureSevenQuaySync

/-!
The dormant part of Harbor lasts exactly m+1 complete visits.
At every corresponding phase-13 observation, site 3 is zero.
The input bit is a single exceptional command before activation.
-/
namespace Rule30.Watched.Control.Seven.Edge.Quay
open Harbor (block readAt detector observed out due)
open Spring (Controls unedited)

def lead (m : Nat) := 15*m+6
def pulses (m : Nat) (b : Bool) (i : Nat) : Bool := if i<lead m then true else if i=lead m then b else
    if i<15*(m+1) then true else Harbor.clock i
def controller (m : Nat) (b : Bool) : Plan where
  pulse := pulses m b
  width := 15*(m+1)
  positive := by omega
  flags i := pulses m b i ^^ Harbor.clock i
  shift := by
    intro i u
    simp [correcting,pulses,lead,show ¬i+1<15*m+6 by omega,show i+1≠15*m+6 by omega,
      show ¬i+1<15*(m+1) by omega]
  issue := by intro t;simp [correcting,update]

def seed (m : Nat) := Harbor.stripe (21+lead m)
def row (m : Nat) (b : Bool) := Harbor.delay b (lead m)

theorem placed (m : Nat) (b : Bool) : Placed (row m b) (seed m) := fun _ => Control.right _ _ _

theorem awake (m : Nat) (b : Bool) : Harbor.Ready (run (row m b) (15*(m+1))) b ∧
    ∀ j<15*(m+1), ¬detector.fires (run (row m b) j) := by
  rw [show 15*(m+1)=lead m+9 by unfold lead;omega]
  exact Harbor.delayed _ _

theorem readyPulse {s : Row} {b : Bool} (h : Harbor.Ready s b) (e : Bool) {j : Nat} (u : j<15) :
    readAt s e j 0=Harbor.clock j := by
  obtain ⟨x,a,rfl⟩ := h
  obtain ⟨l,_⟩ := Harbor.cycle a
  obtain ⟨d,f⟩ := Harbor.walk l
  rcases Nat.lt_trichotomy j 13 with v|v|v
  · obtain ⟨z,q⟩ := f j v
    rw [readAt,if_neg (by omega),q,Control.center,Nat.zero_add];rfl
  · subst j
    rw [readAt,if_neg (by decide),d,Control.center];rfl
  rw [show j=14 by omega,readAt,if_pos rfl,d,Nat.zero_add,Harbor.change,
    Harbor.move 13 _ (by simp [show Harbor.clock 13=true by decide]),Control.center]
  rfl

private theorem stripePulse {n x : Nat} (h : Harbor.Striped x (21+n)) :
    Harbor.Striped (Control.high n x) 21 := (Harbor.wait (r:=Harbor.rail 0) h).1

private theorem beforeInput (m : Nat) (b : Bool) {i : Nat} (h : i<lead m) :
    run (row m b) i 0=true ∧ run (row m b) i 3=false := by
  rw [row,Harbor.delay,Harbor.roll _ _ _ _ (Nat.le_of_lt h),Control.center,
    show lead m-i=lead m-i-1+1 by omega,Harbor.coast,Control.head]
  have a : Harbor.Striped (Harbor.stripe (21+lead m)) (21+i) :=
    fun j u => Harbor.striped _ j (by omega)
  exact ⟨rfl,stripePulse a 2 (by decide)⟩

private theorem pulseAfter (b : Bool) {x : Nat} (h : Harbor.Striped x 21)
    (j : Nat) (u : j<8) :
    run (build (Harbor.backing b) x) (j+1) 0=true ∧
    (j=6 → run (build (Harbor.backing b) x) (j+1) 3=false) := by
  rw [show j+1=1+j by omega,run_add,Harbor.backing,run,run,Control.one _ _ _ (fun _ => h 0 (by decide)),
    Harbor.roll _ _ _ _ (Nat.le_of_lt u),Control.center,show 8-j=8-j-1+1 by omega,Harbor.coast,Control.head]
  refine ⟨rfl,?_⟩
  rintro rfl
  have z : Match (tick b x) (tick b (Harbor.stripe 21)) 20 := by
    apply Match.tick
    intro i w
    exact (h _ w).trans (Harbor.striped 21 i w).symm
  have k := Harbor.moveMatch (n:=14) 6 z 2 (by decide)
  have p : (Control.high 6 (tick b (Harbor.stripe 21))).testBit 2=false := by cases b <;> decide +kernel
  exact k.trans p

theorem early (m : Nat) (b : Bool) {i : Nat} (h : i<15*(m+1)) :
    run (row m b) i 0=(controller m b).pulse i ∧
    (i%15=13 → run (row m b) i 3=false) := by
  by_cases l : i<lead m
  · obtain ⟨a,z⟩ := beforeInput m b l
    exact ⟨by simpa [controller,pulses,l] using a,fun _ => z⟩
  obtain ⟨q,u,_⟩ := Harbor.wait (r:=Harbor.backing b) (Harbor.striped (21+lead m))
  by_cases g : i=lead m
  · subst i
    rw [row,Harbor.delay,u,Control.center,Harbor.backing,Control.head]
    refine ⟨by simp [controller,pulses],?_⟩
    unfold lead;omega
  obtain ⟨j,w,rfl⟩ : ∃ j,j<8 ∧ i=lead m+(j+1) :=
    ⟨i-lead m-1,by unfold lead at *;omega,by omega⟩
  rw [row,Harbor.delay,run_add,u]
  obtain ⟨a,z⟩ := pulseAfter b q j w
  exact ⟨by simpa [controller,pulses,l,g,h] using a,fun k => z (by unfold lead at k;omega)⟩

end Rule30.Watched.Control.Seven.Edge.Quay
