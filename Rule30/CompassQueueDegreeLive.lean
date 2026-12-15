import Rule30.CompassQueueDegreeReturn

/-!
A fixed suffix may force every branch to have real appends, even
when all variable bits vanish. The stationary output still has full
degree on the variable prefix. The selected ray has already been
read at two distinct clocks before the common capture.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Degree
open Pulse (Word)
open Watched (alarm)

def shift (m : Nat) (v : Word) := 2^(3*m)*body v

def delayed (m r wait : Nat) (v : Word) :=
  date q m (k (m+v.length) r) (beginAt (m+v.length) r wait+shift m v)-shift m v

theorem appended (m r wait : Nat) (v : Word) :
    let t := delayed m r wait v
    beginAt (m+v.length) r wait≤t ∧
    full m (fun w => picked r t (w++v)) := by
  let s := shift m v
  let a := beginAt (m+v.length) r wait
  let j := k (m+v.length) r
  obtain ⟨h,_,b⟩ := timing q (m:=m) (k:=j) (a+s) (by unfold j k slot;omega)
  change a≤date q m j (a+s)-s ∧ _
  refine ⟨by omega,?_⟩
  unfold full
  refine Eq.trans (cube_congr ?_) b
  intro w e
  rw [value,List.length_append,e,added,limit,e,Nat.zero_add]
  change tap q j (date q m j (a+s)-s+(s+launch 0 w))=_
  rw [←Nat.add_assoc,Nat.sub_add_cancel (by omega : s≤date q m j (a+s))]

theorem live (m r wait : Nat) :
    let t := delayed m r wait [true]
    beginAt (m+1) r wait≤t ∧
    full m (fun w => picked r t (w++[true])) ∧
    ∀ w : Word, w.length=m →
      generated (localBoard r t (w++[true])) r (launch 0 (w++[true])) (slot (m+1) r) ((w++[true]).count true) := by
  obtain ⟨a,b⟩ := appended m r wait [true]
  refine ⟨a,b,?_⟩
  intro w h
  simpa only [List.length_append,h,List.length_cons,List.length_nil] using
    repeated r (delayed m r wait [true]) (w:=w++[true]) (by simp)

def stage (r : Nat) (w : Word) (i : Nat) :=
  2^(k w.length r)*i-launch 0 w

def sample (r t : Nat) (w : Word) (u : Nat) :=
  run (board r t w) (tick u) (Station.start (tick t)+↑(tick u))

theorem stageTime (r : Nat) (w : Word) {i : Nat} (h : 0<i) :
    launch 0 w+stage r w i=2^(k w.length r)*i := by
  have a : launch 0 w≤2^(k w.length r)*i :=
    Nat.le_trans (range 0 w).2 (Nat.le_trans
      (Nat.pow_le_pow_right (by decide) (by unfold k slot limit;omega))
      (Nat.le_mul_of_pos_right _ h))
  exact Nat.add_sub_of_le a

theorem stageBit (r t : Nat) (w : Word) {i : Nat} (h : 0<i) :
    sample r t w (stage r w i)=decide (i%2=1) := by
  let u := stage r w i
  have a := Station.retained grow w _ (tick t) (tick u) _ (Int.le_refl (q.tap (k w.length r)))
  rw [Int.sub_add_cancel,Queue.encoded,install,Panel.deck] at a
  rw [sample,placed]
  refine Eq.trans a ?_
  change Ruler.frame (q.stream _) (q.P*u) _=_
  rw [q.offset,stageTime _ _ h,q.active]

theorem earlier (r t wait : Nat) (w : Word) (h : beginAt w.length r wait≤t) :
    0<stage r w 1 ∧ stage r w 1<stage r w 110 ∧
    stage r w 110<stage r w 111 ∧ stage r w 111<t ∧
    sample r t w (stage r w 1)=true ∧ sample r t w (stage r w 110)=false ∧
    sample r t w (stage r w 111)=true := by
  have z : launch 0 w≤2^(slot w.length r) :=
    Nat.le_trans (range 0 w).2 (Nat.pow_le_pow_right (by decide) (by unfold limit slot;omega))
  have m : 2^(k w.length r)=2^(slot w.length r)*4 := by rw [k,Nat.pow_add]
  have := Nat.two_pow_pos (slot w.length r)
  unfold beginAt at h
  refine ⟨?_,?_,?_,?_,stageBit _ _ _ (by decide),stageBit _ _ _ (by decide),
    stageBit _ _ _ (by decide)⟩ <;> unfold stage <;> omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Degree
