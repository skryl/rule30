import Rule30.ForwardBroadcastTable

/-!
The computed result at the third site survives the gap. It is the
literal C used to address D or E on the next visit.
-/
namespace Rule30.ForwardBroadcast
open RingScan ForwardReach ForwardBalance ForwardSwitch
open ForwardWall (Through Edge)

def planFor (b : Block) := dates b.slot.code (b.slot.mode b.base)
def loadAt (b : Block) := b.slot.flight+(planFor b).load
def writeAt (b : Block) := b.slot.flight+(planFor b).write
def resultAt (b : Block) := b.slot.flight+(planFor b).result
def beforeAt (b : Block) := b.slot.flight+(planFor b).before
def afterAt (b : Block) := b.slot.flight+(planFor b).after

def load (b : Block) (x : Tape) := (b.view x (loadAt b)).low
def write (b : Block) (x : Tape) := (b.view x (writeAt b)).low
def result (b : Block) (x : Tape) := (b.view x (resultAt b)).low
def address (b : Block) (x : Tape) := (planFor b).address (load b x)

def Run (b : Block) (x : Tape) :=
  write b x=(planFor b).written (load b x) ∧
  result b x=(planFor b).finish b.power (load b x) ∧
  load b (steps x b.period)=result b x ∧
  (b.view x (afterAt b)).targets=(b.view x (beforeAt b)).targets.toggle (address b x)

variable {b : Block} {x : Tape}

theorem bounds (b : Block) :
    let p := planFor b
    p.load<p.write ∧ p.write<p.result ∧ p.result≤2128 ∧
    p.load<p.before ∧ p.before<p.after ∧ p.after≤2128 := by
  obtain ⟨a,c,d,_⟩ := writes b.slot.code (b.slot.mode b.base)
  obtain ⟨e,f,g,_⟩ := routes b.slot.code (b.slot.mode b.base)
  exact ⟨a,c,d,e,f,g⟩

theorem ordered (h : Active b) :
    loadAt b<writeAt b ∧ writeAt b<resultAt b ∧ resultAt b<b.period ∧
    loadAt b<beforeAt b ∧ beforeAt b<afterAt b ∧ afterAt b<b.period := by
  have := bounds b
  have := h.span
  unfold loadAt writeAt resultAt beforeAt afterAt Block.period
  omega

theorem entry_at (h : Active b) (a : Through x b.base b.d)
    (t : Nat) (e : t≤2128) :
    (b.view x (b.slot.flight+t)).low=
      entry b.slot.code true (b.slot.atContact x).index t := by
  have m := h.circuit.arm.copy a
  have := m.range
  rw [Block.view,Block.d,frame_low,steps_add,ForwardBalance.read,
    m.cone.observe (by omega) (by omega) t (by omega)]
  rfl

theorem operation (h : Active b) (a : Through x b.base b.d) : Run b x := by
  have := bounds b
  have m := h.circuit.arm.copy a
  let p := planFor b
  let z := steps x b.slot.flight
  have f := (writes b.slot.code (b.slot.mode b.base)).2.2.2.2 (b.slot.atContact x).index
  have r := f.2.2.2.2.2 (b.slot.atContact (steps x b.slot.period)).d
  rw [decode,←h.circuit.contact a,restore] at r
  have q := (routes b.slot.code (b.slot.mode b.base)).2.2.2
    (z (b.d+1)) (cells z (b.d+1)).index
  unfold Run
  refine ⟨?_,?_,?_,?_⟩
  · unfold write load writeAt loadAt
    rw [entry_at h a _ (by omega),entry_at h a _ (by omega)]
    exact f.1
  · unfold result load resultAt loadAt
    rw [entry_at h a _ (by omega),entry_at h a _ (by omega)]
    exact f.2.1
  · unfold load result loadAt resultAt Block.period
    rw [entry_at h (h.circuit.refresh a) _ (by omega),entry_at h a _ (by omega)]
    exact r
  unfold address load afterAt beforeAt loadAt Block.view Block.d
  rw [observed m _ (by omega),observed m _ (by omega),observed m _ (by omega)]
  exact q

theorem reload (h : Active b) (a : Through x b.base b.d) :
    load b (steps x b.period)=(planFor b).finish b.power (load b x) :=
  (operation h a).2.2.1.trans (operation h a).2.1

theorem transfer (h : Active b) (a : Through x b.base b.d) :
    let z := steps x b.period
    (b.view z (afterAt b)).targets=(b.view z (beforeAt b)).targets.toggle
      ((result b x).c ^^ (planFor b).swap) := by
  have g := (operation (x:=steps x b.period) h (h.circuit.refresh a)).2.2.2
  unfold address Dates.address at g
  rw [(operation h a).2.2.1] at g
  exact g

/-- Beyond a finite edge every first contact has 0000 in its four rays. -/
theorem first_contact (h : Active b) (e : Edge b.base b.slot.f) :
    b.slot.atContact b.base=bits 0 := by
  have r := h.circuit.arm.arrival.2.1
  have w := e.march b.slot.flight
  rw [Place.atContact,cells,w.after _ (by omega),w.after _ (by omega),
    w.after _ (by omega),w.after _ (by omega)]
  rfl

theorem first_change (h : Active b) (e : Edge b.base b.slot.f) (u : b.power=false) :
    (result b b.base).c=(!(load b b.base).c) := by
  have := bounds b
  have a : Through b.base b.base b.d := fun _ _ => rfl
  have f := (writes b.slot.code (b.slot.mode b.base)).2.2.2.1 u
  unfold result resultAt load loadAt
  rw [entry_at h a _ (by omega),entry_at h a _ (by omega),first_contact h e]
  exact f

end Rule30.ForwardBroadcast
