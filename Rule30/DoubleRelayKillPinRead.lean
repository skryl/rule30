import Rule30.DoubleRelayKillPinRun

/-!
Contact zero means the source has already stopped. Otherwise
the physical written digits, the older crossings, their FIFO
readback, and each final payload head reproduce the source.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin
open Serial (writeTime)
set_option Elab.async false

def high (x : Row) (n : Nat) := run x (time n+2) (-301)
def live (x : Row) (n : Nat) := run x (time n) (-300)
def head (s : Supply) (x : Row) (k p : Nat) :=
  if p=0 then !Admission.raw x (index s k 0) else
  if p<4 then Admission.raw x (index s k (p+p/2)) else
  if p<s.later.length+4 then older s k (p-4) x else
  if p=s.later.length+4 then live x (Fresh.held s k s.later.length) else
  if p<s.later.length+7 then Admission.raw x (reuse s k (p-(s.later.length+5))) else
  if p=s.later.length+7 then live x (reuse s k 2) else
  high x (marker s k (p-(s.later.length+8)))
def sourceRead (s : Supply) (x : Row) (k p : Nat) :=
  if live x (index s k 0) then some (head s x k p) else none

variable {s : Supply} {f : Renew.Route} {z y : Bits} {k : Nat}

theorem active (e : Renew.spin f z k=some y) (i : Nat) (l : i<turns s.later) :
    live (input s f z) (index s k i)=true := by
  rw [live,(measured _ _ _ _).1,decide_eq_true_eq]
  rw [Ne,stopped,(clock _ _ _ l).1,e]
  simp

theorem present (s : Supply) (e : Renew.spin f z k=some y) (i : Nat) (l : i<turns s.later) :
    panel (input s f z) (index s k i)=(wire (old s k) i).send y := by
  have h := written s f z (index s k i)
  rw [atTime _ _ _ _ _ l,e,send] at h
  exact twoPins h

theorem front (s : Supply) (e : Renew.spin f z k=some y) :
    let x := input s f z
    panel x (index s k 0)=invert true y ∧ panel x (index s k 1)=invert true y ∧
      panel x (index s k 2)=y ∧ panel x (index s k 3)=swap y ∧
      panel x (index s k 4)=invert true (swap y) ∧ panel x (index s k 5)=swap y := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    rw [present _ e _ (by unfold turns;omega)] <;>
    simp [wire,orient,Wire.send,swap,invert]

theorem crossed (s : Supply) (e : Renew.spin f z k=some y) (j : Nat) (l : j<s.later.length) :
    let x := input s f z
    panel x (cross s k j 0)=y ∧ panel x (cross s k j 1)=invert (bit (old s k) j) y ∧
      panel x (cross s k j 2)=y ∧ panel x (cross s k j 3)=swap y ∧
      older s k j x=bit (old s k) j := by
  have u : j<(old s k).length := by rwa [old_length]
  have a : panel (input s f z) (cross s k j 0)=y := by
    rw [cross,present _ e _ (by unfold turns;omega),across _ _ _ u (by decide)]
    simp [straight,Wire.send]
  have b : panel (input s f z) (cross s k j 1)=invert (bit (old s k) j) y := by
    rw [cross,present _ e _ (by unfold turns;omega),across _ _ _ u (by decide)]
    simp [orient,Wire.send,invert]
  refine ⟨a,b,?_,?_,?_⟩
  · rw [cross,present _ e _ (by unfold turns;omega),across _ _ _ u (by decide)]
    simp [straight,Wire.send]
  · rw [cross,present _ e _ (by unfold turns;omega),across _ _ _ u (by decide)]
    simp [back,Wire.send]
  rw [older,firstPin a,firstPin b]
  simp [invert]

theorem used (s : Supply) (e : Renew.spin f z k=some y) :
    panel (input s f z) (reuse s k 0)=y ∧ panel (input s f z) (reuse s k 1)=swap y := by
  constructor <;>
    rw [reuse,present _ e _ (by unfold turns resume;omega),←Fresh.begin s k,
      returnAt _ _ (by decide)] <;>
    simp [straight,back,Wire.send]

theorem marked (s : Supply) (e : Renew.spin f z k=some y) (i : Nat) (l : i<6) :
    high (input s f z) (marker s k i)=decide (y=target i) := by
  rw [high,(measured _ _ _ _).2,marker,atTime _ _ _ _ _ (by unfold resume turns;omega),
    ←Fresh.begin s k,emitting,e]
  simp [tied]

theorem previous (s : Supply) (e : Renew.spin f z k=some y) (p : Nat) (l : p≤s.later.length) :
    let x := input s f z
    let a := Admission.raw x (index s k 2)
    let b := Admission.raw x (index s k 5)
    (Renew.source s f z (phases s.later*k+(p+4))).tape=(old s k).drop p++[true,a,b] ∧
      panel x (Fresh.held s k p)=(a,b) ∧
      Admission.raw x (reuse s k 0)=a ∧ Admission.raw x (reuse s k 1)=b := by
  obtain ⟨_,_,a,_,_,b⟩ := front s e
  obtain ⟨u,v⟩ := used s e
  dsimp only
  rw [firstPin a,firstPin b]
  refine ⟨?_,?_,firstPin u,firstPin v⟩
  · rw [Renew.reached _ _ _ _ _ (by unfold phases;omega),e]
    change Renew.queue (old s k) s.later f y (p+4)=_
    rw [Renew.before _ _ _ _ _ (by omega),delayed _ _ _ _ l];rfl
  rw [Fresh.held,present _ e _ (by unfold turns;omega),held _ _ (by rwa [old_length])]
  simp [straight,Wire.send,swap]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin
