import Rule30.CyclicScanChoiceFifo

/-! An extra record with a fixed low-contribution pair carries
a copy of B. All letters of the first generated tape, including its
optional leading zero, pass through a single stationary column in order.
The fresh copy is separate from the first letter at the release panel. -/
namespace Rule30.CyclicScan.Choice
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

namespace Full

def extra (v : Word) := v.headD false::false::v
def extend (e : Encoding) : Encoding :=
  {e with start := fun v => e.start (extra v), data := fun v => e.data (extra v)}
theorem extend.row (e : Encoding) (v : Word) : (extend e).row v=e.row (extra v) := rfl
def code (r : Nat) : Encoding := extend (Choice.code r)
def packed (b : Bool) (w : Word) : Input := (false,b)::pairs w
def orbit (r : Nat) (b : Bool) (w : Word) := run ((code r).row (input b w))

variable (r : Nat) (b : Bool) (w : Word)

theorem size : (packed b w).length=w.length+1 := by rw [packed,List.length_cons,pairs.length]
theorem ones : high (packed b w)=w.count true := by
  rw [packed,CyclicScan.high,List.map_cons,List.count_cons]
  exact (show high (pairs w)+0=w.count true by rw [pairs.high];rfl)

theorem encoded : orbit r b w=stream r b (packed b w) := by
  rw [orbit,code,extend.row,printed,print]
  have f : encode (extra (input b w)).tail=packed b w := by
    change (false,b)::encode (input b w).tail=_
    rw [parse];rfl
  rw [f];rfl

theorem launch : Bridge (orbit r b w) (Gate.stage (w.length+1)) (links r (w.length+1)) b := by
  have h := live (packed b w) r b
  rw [size] at h
  rw [encoded,stream,size]
  exact h

theorem meaning : call (orbit r b w) (Gate.stage (w.length+1)) (links r (w.length+1)) ↔
    Stops (start b w) := by
  have h := (incoming (packed b w) (links r (w.length+1)) b).2
  rw [Gate.survives,ones,after,size] at h
  rw [call,offset,(launch r b w).face.real,encoded,stream,size,h,stops]
  simp only [decide_eq_false_iff_not,Nat.not_lt,Nat.le_zero]

theorem correct : (∃ t, Meter.alarm (orbit r b w) t) ↔ Stops (start b w) :=
  (launch r b w).detect.trans (meaning r b w)

theorem firstDate (t : Nat) :
    CyclicScan.Canal.first (orbit r b w) t ↔ Stops (start b w) ∧ t=date r b (w.length+1) := by
  rw [(launch r b w).first,meaning];rfl

def prefixAt (y : Nat → Row) (j : Int) (d : Nat) :=
  let z := j-↑d+248
  if y 248 (z+2) then [y 248 z] else []
def prefixDue (y : Nat → Row) (j : Int) (d : Nat) :=
  if y d (j+2) then [d] else []
def storage (y : Nat → Row) (j : Int) (m : Nat) :=
  prefixAt y j (frontAt m)++collect (store y j) m 1 (m-1)
def dates (y : Nat → Row) (j : Int) (m : Nat) :=
  prefixDue y j (frontAt m)++collect (due y j) m 1 (m-1)

theorem order (y : Nat → Row) (j : Int) (m : Nat) (l : 1≤m) :
    Ordered 249 (Gate.stage m) (dates y j m) := by
  have h : Ordered 249 (floorAt m 1) (prefixDue y j (frontAt m)) := by
    rw [prefixDue]
    split
    · simp [Ordered];unfold floorAt frontAt;omega
    simp [Ordered]
  have f := collect.ordered y j m 1 (m-1)
  have g := h.join f (by unfold floorAt;omega) (by unfold floorAt;omega)
  refine ⟨g.1,?_⟩
  intro i e
  have := g.2 i e
  unfold floorAt Gate.stage at *
  omega

theorem fifo :
    let y := orbit r b w
    let m := w.length+1
    let j := headAt r m
    let s := storage y j m
    let d := dates y j m
    s=queued b w ∧ s=d.map (sample y j) ∧ Ordered 249 (Gate.stage m) d := by
  dsimp only
  refine ⟨?_,?_,order _ _ _ (by omega)⟩
  all_goals
    have f := collect.flow r b w [(false,b)]
    have q := header r b (pairs w) b
    simp only [List.cons_append,List.nil_append,List.length_cons,List.length_nil,
      pairs.length] at f q
    rw [encoded,packed,storage,prefixAt,Nat.add_sub_cancel,f.1,q.2.1.1,q.2.1.2.2]
  · rw [queued,lead]
  rw [dates,prefixDue,Nat.add_sub_cancel,List.map_append,f.2,q.2.2.2.2]
  cases b
  · rfl
  simp only [↓reduceIte,List.map_cons,List.map_nil,sample,q.2.2.1]

theorem readout :
    let y := orbit r b w
    let m := w.length+1
    let j := headAt r m
    move (start b w) (input b w).length=atPhase true ((dates y j m).map (sample y j)) := by
  obtain ⟨h,k,_⟩ := fifo r b w
  rw [pass,←h,k]

end Full

end Rule30.CyclicScan.Choice
