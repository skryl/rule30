import Rule30.DoubleRelayDuetContact
import Rule30.DoubleRelayFreshPairPort

/-!
Each opening singleton can be changed at the same cell four
ticks before its write. A low companion is allowed. The second
intervention, if made, is on the evolving first trajectory.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Duet
set_option Elab.async false

def modify (i : Nat) (z : Bits) (b : Bool) : Bits :=
  if i=1 then (z.1 ^^ b,z.2) else (z.1,z.2 ^^ b)
def patch (x : Row) (b : Bool) := if b then flip (run x 659) else run x 659
def emit (x : Row) (b : Bool) := run (patch x b) 4
def leave (x : Row) (b : Bool) := run (emit x b) 7144
def second (x : Row) (b : Bool) := run (leave (run x 7807) b) (7807*2)
def writes (x : Row) (mask : Bits) : Bits :=
  (emit (run x 7807) mask.1 (-301),emit (second x mask.1) mask.2 (-301))
def through (x : Row) (mask : Bits) := leave (second x mask.1) mask.2
def masked (z mask : Bits) : Bits := (z.1 ^^ mask.1,z.2 ^^ mask.2)

variable {s : Supply} {f : Renew.Route} {k i : Nat} {x : Row} {z : Bits}

theorem only (x : Row) (b : Bool) (j : Int) :
    patch x b j≠run x 659 j ↔ b=true ∧ j= -301 := by
  cases b
  · simp [patch]
  simp [patch,flip,Recurrent.toggle_one]

private theorem west (x : Row) (n : Nat) (j : Int) (l : j+n< -301) :
    run (flip x) n j=run x n j := by
  induction n generalizing j with
  | zero => rw [run,run,flip,Recurrent.toggle,if_neg (by omega)]
  | succ n ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

private theorem complement (d : Word) (f : Renew.Route) (i : Nat) (u : i=1 ∨ i=4) :
    instruction d f i=PairEdit.op false := by
  funext q
  rw [instruction,if_neg (by unfold turns;omega)]
  rcases u with rfl|rfl
  · rw [show wire d 1=entry by rfl,show wire d (1+1)=straight by rfl]
    decide +revert +kernel
  rw [show wire d 4=orient true true by rfl,show wire d (4+1)=back by rfl]
  decide +revert +kernel

private theorem complementLabel (s : Supply) (k i : Nat) (z : Bits) (u : i=1 ∨ i=4) :
    PairEdit.invertFirst (labelAt s k (i+1) (some z))=
      labelAt s k (i+1) (some (modify i z true)) := by
  unfold labelAt
  rcases u with rfl|rfl
  · rw [show wire (old s k) (1+1)=straight by rfl]
    cases z;decide +revert +kernel
  rw [show wire (old s k) (4+1)=back by rfl]
  cases z;decide +revert +kernel

theorem Slot.edited (a : Slot s f k i (some z) x) (u : i=1 ∨ i=4) (b : Bool) :
    Job.Early (emit x b) (Card.tape (schedule s f) (index s k i+1+1))
      (labelAt s k (i+1) (some (modify i z b))) := by
  have l : i+1<turns s.later := by unfold turns;omega
  have d := a.early l
  cases b with
  | false =>
    rw [show modify i z false=z by simp [modify],emit,patch,if_neg (by decide),←run_add]
    exact d
  | true =>
    have t := a.ready.prepared
    rw [ordinarySlot _ _ _ _ l,complement _ _ _ u] at t
    have e := Job.entered (f:=PairEdit.op false) t a.ready.2
    have g := PairEdit.changedPacket (e:=false) e
    have h : PairEdit.op false (labelAt s k i (some z))=labelAt s k (i+1) (some z) := by
      rw [←complement (old s k) f i u,labelAt,advancing _ _ _ (by rwa [count])];rfl
    rw [h,complementLabel _ _ _ _ u] at g
    refine ⟨?_,g⟩
    intro j hj
    rw [emit,patch,if_pos rfl,shift,west _ _ _ (by omega),←run_add]
    exact d.base j hj

theorem Slot.issue (a : Slot s f k i (some z) x) (u : i=1 ∨ i=4) (b : Bool) :
    emit x b (-301)=((if i=1 then z.1 else z.2) ^^ b) ∧
      Slot s f k (i+1) (some (modify i z b)) (leave x b) := by
  have g := a.edited u b
  have t := g.advance.returned
  rw [←run_add,show index s k i+1=index s k (i+1) by unfold index;omega] at t
  refine ⟨?_,fun h => by contradiction,t⟩
  rw [g.raw,labelAt,send,Admission.high]
  rcases u with rfl|rfl <;> simp [modify,wire,Wire.send,orient,swap]

theorem Slot.two (a : Slot s f k 0 (some z) x) (m : Bits) :
    writes x m=masked z m ∧ Slot s f k 5 (some (masked z m)) (through x m) := by
  have t := a.step (by unfold turns;omega)
  obtain ⟨h,u⟩ := t.issue (.inl rfl) m.1
  have v := u.to (j:=4) (by decide) (by unfold turns;omega)
  obtain ⟨g,w⟩ := v.issue (.inr rfl) m.2
  exact ⟨Prod.ext h g,w⟩

theorem unedited (x : Row) :
    through x (false,false)=run x (7807*5) ∧
      writes x (false,false)=(run x (7807+663) (-301),run x (7807*4+663) (-301)) := by
  simp only [through,writes,second,leave,emit,patch,Bool.false_eq_true,if_false,←run_add]
  exact ⟨trivial,trivial⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Duet
