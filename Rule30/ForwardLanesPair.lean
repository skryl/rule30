import Rule30.ForwardLanesTable
import Rule30.ForwardLanesGate

/-!
At the load the two received bits occur together up to fixed signs.
The first one selects a payload. The second one then controls which
of the same two payloads to toggle. C is reloaded exactly as written.
-/
namespace Rule30.ForwardLanes
open RingScan ForwardReach ForwardBalance ForwardSwitch
open ForwardBroadcast (Line)
open ForwardWall (Through Edge)

def dates (b : Block) := plan b.slot.code (b.slot.mode b.base)
def loadAt (b : Block) := b.slot.flight+(dates b).load
def firstAt (b : Block) := b.slot.flight+(dates b).first
def secondAt (b : Block) := b.slot.flight+(dates b).second
def closeAt (b : Block) := b.slot.flight+(dates b).close
def beforeAt (b : Block) := b.slot.flight+(dates b).before
def afterAt (b : Block) := b.slot.flight+(dates b).after

def load (b : Block) (x : Tape) := (b.view x (loadAt b)).raw
def mid (b : Block) (x : Tape) := (b.view x (firstAt b)).raw
def result (b : Block) (x : Tape) := (b.view x (secondAt b)).raw
def done (b : Block) (x : Tape) := (b.view x (closeAt b)).low
def address (b : Block) (x : Tape) := (dates b).address (take (load b x))

def Run (b : Block) (x : Tape) :=
  (load b x).a=(control b x ^^ (dates b).signA) ∧
  (load b x).b=(record b x ^^ (dates b).signB) ∧
  Toggles (dates b) b.power (load b x) (mid b x) (result b x) (done b x) ∧
  take (load b (steps x b.period))=done b x ∧
  (b.view x (afterAt b)).targets=(b.view x (beforeAt b)).targets.toggle (address b x)

variable {b : Block} {x : Tape}

theorem bounds (b : Block) :
    let p := dates b
    202≤p.load ∧ p.load<p.first ∧ p.first<p.second ∧ p.second≤p.close ∧ p.close≤2128 ∧
    p.load<p.before ∧ p.before<p.after ∧ p.after≤2128 := by
  obtain ⟨a,c,d,e,f,_⟩ := writes b.slot.code (b.slot.mode b.base)
  obtain ⟨g,i,j,_⟩ := routes b.slot.code (b.slot.mode b.base)
  exact ⟨a,c,d,e,f,g,i,j⟩

theorem ordered (h : Active b) :
    (∀ p, arrival b p≤loadAt b) ∧
    loadAt b<firstAt b ∧ firstAt b<secondAt b ∧ secondAt b≤closeAt b ∧
    closeAt b<b.period ∧ loadAt b<beforeAt b ∧ beforeAt b<afterAt b ∧ afterAt b<b.period := by
  have := bounds b
  have := h.span
  unfold loadAt firstAt secondAt closeAt beforeAt afterAt Block.period
  refine ⟨?_,by omega⟩
  intro p
  unfold arrival
  cases p <;> simp [offset] <;> (try split) <;> omega

theorem entry_at (h : Active b) (a : Through x b.base b.d)
    (t : Nat) (e : t≤2128) :
    (b.view x (b.slot.flight+t)).raw=
      sample (ForwardCarry.driver b.slot.code true) (b.slot.atContact x).index t := by
  have m := h.circuit.arm.copy a
  have := m.range
  rw [Block.view,Block.d,frame,steps_add,m.cone.observe (by omega) (by omega) t (by omega)]
  rfl

theorem operation (h : Active b) (a : Through x b.base b.d) : Run b x := by
  have := bounds b
  have l : ∀ p, offset b.slot.code p≤202 := by intro p;cases p <;> simp [offset] <;> split <;> decide
  have m := h.circuit.arm.copy a
  let z := steps x b.slot.flight
  have f := (writes b.slot.code (b.slot.mode b.base)).2.2.2.2.2.2 (b.slot.atContact x).index
  have r := f.2.2.2 (b.slot.atContact (steps x b.slot.period)).d
  rw [decode,←h.circuit.contact a,restore] at r
  have q := (routes b.slot.code (b.slot.mode b.base)).2.2.2
    (z (b.d+1)) (cells z (b.d+1)).index
  unfold Run
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [control,word,main_site]
    change _=(((b.view x (arrival b (first b))).raw.a) ^^ (dates b).signA)
    have := l (first b)
    unfold load loadAt arrival
    rw [entry_at h a _ (by omega),entry_at h a _ (by omega)]
    exact f.1
  · rw [record,word,other_site]
    change _=(((b.view x (arrival b (!first b))).raw.b) ^^ (dates b).signB)
    have := l (!first b)
    unfold load loadAt arrival
    rw [entry_at h a _ (by omega),entry_at h a _ (by omega)]
    exact f.2.1
  · unfold load mid result done loadAt firstAt secondAt closeAt Frame.low
    rw [entry_at h a _ (by omega),entry_at h a _ (by omega),
      entry_at h a _ (by omega),entry_at h a _ (by omega)]
    exact f.2.2.1
  · unfold load done loadAt closeAt Block.period Frame.low
    rw [entry_at h (h.circuit.refresh a) _ (by omega),entry_at h a _ (by omega)]
    exact r
  unfold address load afterAt beforeAt loadAt Block.view Block.d
  rw [observed m _ (by omega),observed m _ (by omega),observed m _ (by omega)]
  exact q

theorem reload (h : Active b) (a : Through x b.base b.d) :
    take (load b (steps x b.period))=(dates b).act b.power (take (load b x)) :=
  (operation h a).2.2.2.1.trans (operation h a).2.2.1.2.2.2.2.1

theorem saved (h : Active b) (a : Through x b.base b.d) :
    (load b (steps x b.period)).c=(result b x).c := by
  have r := operation h a
  exact (congrArg Triple.c r.2.2.2.1).trans r.2.2.1.2.2.2.2.2

theorem use (h : Active b) (a : Through x b.base b.d) :
    let z := steps x b.period
    (b.view z (afterAt b)).targets=(b.view z (beforeAt b)).targets.toggle
      ((result b x).c ^^ (dates b).swap) := by
  have g := (operation (x:=steps x b.period) h (h.circuit.refresh a)).2.2.2.2
  unfold address Schedule.address take at g
  rw [saved h a] at g
  exact g

theorem first_change (h : Active b) (e : Edge b.base b.slot.f) (u : b.power=false) :
    (done b b.base).c=(!(load b b.base).c) := by
  have := bounds b
  have a : Through b.base b.base b.d := fun _ _ => rfl
  have f := (writes b.slot.code (b.slot.mode b.base)).2.2.2.2.2.1 u
  unfold done closeAt load loadAt Frame.low
  rw [entry_at h a _ (by omega),entry_at h a _ (by omega),ForwardBroadcast.first_contact h e]
  exact f

end Rule30.ForwardLanes
