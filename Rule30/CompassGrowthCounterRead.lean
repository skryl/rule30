import Rule30.CompassGrowthCounterGate

/-!
A live observer retains only its tap index. The old bit, its
Rule 30 successor and the auxiliary bit select the next tap and
observation delay. A bounded scan measures both balances and
the instruction from the current row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Track
open Ruler (frame)
open Two (Config)

variable (q : Track)

def extraBit (z : Row) (j : Nat) := !z (q.ray j) && z (q.aux j)
def written (z : Row) (j : Nat) := frame z 1 (q.ray j)
def delayFrom (z : Row) (j : Nat) :=
  let b := z (q.ray j)
  q.delay j b (q.extraBit z j) (b ^^ q.written z j)

def nextTap (z : Row) (j : Nat) :=
  if !z (q.ray j) && !z (q.aux j) && q.written z j then j+1 else j

def follow (m : Row × Nat) : Row × Nat :=
  (frame m.1 (q.delayFrom m.1 m.2),q.nextTap m.1 m.2)

theorem watch {p : Slot} (h : q.Valid p) :
    let z := q.row p
    let j := p.index
    z (q.ray j)=p.out ∧ q.extraBit z j=p.extra ∧
      q.written z j=(p.out ^^ decide (q.age p=q.finish j)) ∧
      q.delayFrom z j=q.cost p ∧ q.nextTap z j=(q.next p).index := by
  have a : q.row p (q.ray p.index)=p.out := (q.gate h).bit
  have b : q.extraBit (q.row p) p.index=p.extra := q.extra h
  have c : q.written (q.row p) p.index=(p.out ^^ decide (q.age p=q.finish p.index)) := by
    rw [written,ray,(q.gate h).write,(q.gate h).bit,(q.gate h).flag]
    rfl
  refine ⟨a,b,c,?_,?_⟩
  · dsimp only
    rw [delayFrom,a,b,c,(q.duration h).2]
    simp
  dsimp only
  rw [nextTap,a,c]
  cases p with
  | grow _ | boot _ =>
    rw [q.auxiliary h rfl];rfl
  | move j o s =>
    cases o
    · rw [q.auxiliary h rfl]
      by_cases e : s=q.finish j <;>
        simp [next,Slot.out,Slot.index,Slot.extra,age,e]
    by_cases e : s=q.finish j <;>
      simp [next,Slot.out,Slot.index,Slot.extra,age,e,entry]

theorem follow_step {p : Slot} (h : q.Valid p) :
    q.follow (q.row p,p.index)=(q.row (q.next p),(q.next p).index) := by
  have a := (q.watch h).2.2.2
  simp only [follow,a.1,a.2,(q.step h).2]

theorem follow_all {p : Slot} (h : q.Valid p) (k : Nat) :
    let v := iterateSource q.next p k
    iterateSource q.follow (q.row p,p.index) k=(q.row v,v.index) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [iterateSource,q.follow_step h]
    exact ih (q.fresh h)

def distance (j : Nat) := (q.d.tape.e.site-q.ray j).toNat
def measure (z : Row) (j : Nat) :=
  let first := Odometer.first (fun i => z (q.ray j+1+↑i)) (q.distance j)
  (q.distance j-(first+1))/2

theorem measured {p : Slot} (h : q.Valid p) : q.measure (q.row p) p.index=q.age p := by
  let r := q.ray p.index
  let w := q.d.tip (q.age p)
  let k := (w-r-1).toNat
  have g := (q.gate h).marker
  have o : r<w := g.order
  have t : w=q.d.tape.e.site-2*↑(q.age p) := rfl
  have e : Odometer.first (fun i => q.row p (r+1+↑i)) (q.distance p.index)=k := by
    apply Tally.found
    · change k≤(q.d.tape.e.site-r).toNat
      unfold k
      omega
    · rw [show r+1+↑k=w by unfold k;omega];exact g.first
    intro i hi
    exact g.gap _ (by change r<r+1+↑i;omega) (by change r+1+↑i<w;unfold k at hi;omega)
  unfold measure
  unfold r at e
  rw [e]
  change ((q.d.tape.e.site-r).toNat-(k+1))/2=q.age p
  unfold k
  omega

def read (z : Row) (j : Nat) : Config PC :=
  let s := q.measure z j
  if q.extraBit z j then
    if z (q.ray j+2) then ⟨.grow,(s-q.start j)/2-1,0⟩
    else ⟨.grow,(q.finish j-s)/2-1,(s-q.start j)/2⟩
  else q.report (.move j (z (q.ray j)) s)

theorem readout {p : Slot} (h : q.Valid p) : q.read (q.row p) p.index=q.report p := by
  have a := q.watch h
  have f : q.row p (q.ray p.index+2)=decide (q.age p=q.finish p.index) := (q.gate h).flag
  rw [read,q.measured h,a.2.1,a.1,f]
  cases p with
  | move j o s => rfl
  | boot s =>
    have e : s≠q.finish 0 := Nat.ne_of_lt h.2.1
    simp [report,Slot.index,Slot.extra,age,e]
  | grow j =>
    simp [report,Slot.index,Slot.extra,age,q.size,Nat.add_sub_cancel_left]
    omega

def jump (pc : PC) (bit : Bool) : PC :=
  match pc with
  | .testX => if bit then .putY else .testY
  | .testY => if bit then .grow else .putX
  | .putX => .testY
  | .putY => .testX
  | .grow => .testX

theorem branch {p : Slot} (h : q.Valid p) :
    (q.report (q.next p)).pc=jump (q.report p).pc (q.written (q.row p) p.index) := by
  rw [q.instruction h,(q.watch h).2.2.1]
  cases p with
  | grow _ | boot _ => rfl
  | move j o s =>
    have a := q.size j
    simp only [Valid] at h
    by_cases mid : (s-q.start j)%2=1
    · cases o <;> simp [Two.step,program,report,jump,mid]
    have f : (q.finish j-s)/2=0 ↔ s=q.finish j := by omega
    cases o <;> simp [Two.step,program,report,jump,mid,Slot.out,Slot.index,age,f] <;>
      split <;> simp_all

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Track
