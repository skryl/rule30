import Rule30.CompassGrowthCounterWire

/-!
Changing the completed X-zero write to a 1 redirects the next
transfer. The entire opposite leg, through its final zero test,
is then read by the same observer without further edits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Track
open Ruler (frame add same)
open HeadContact (Train)

variable (q : Track)

def completed (j : Nat) := frame (q.row (q.last j true)) 1
def rest (j : Nat) := q.period j+q.start j-q.finish j-1
def edited (j : Nat) := frame (replace (q.completed j) (q.ray j) true) (q.rest j)

theorem delivered (j : Nat) :
    q.completed j (q.ray j)=false ∧ 0<q.rest j ∧
      frame (q.completed j) (q.rest j)=q.row (q.entry j false) := by
  have a := q.bounds j
  have b : q.written (q.row (q.last j true)) j=(true ^^ decide (q.finish j=q.finish j)) :=
    (q.watch (q.final j true)).2.2.1
  refine ⟨by change q.written _ _=_;rw [b];simp,by unfold rest;omega,?_⟩
  rw [completed,row,←add,←add,row]
  apply congrArg (frame q.d.tape.e.seed)
  simp [time,base,Slot.phase,Slot.index,entry,last,age,rest]
  omega

theorem directions (j : Nat) :
    Rightmost (q.row (q.entry j true)) (q.row (q.entry j false)) (q.ray j) := by
  have a : q.row (q.entry j true) (q.ray j)=true := (q.gate (q.first j true)).bit
  have b : q.row (q.entry j false) (q.ray j)=false := (q.gate (q.first j false)).bit
  refine ⟨by rw [a,b];decide,?_⟩
  let i := q.d.tape.i+4*j
  have f (o : Bool) : q.row (q.entry j o)=
      frame (q.d.tape.e.phase (2^i*(if o then 31 else 32))) (q.start j) := by
    rw [row,time,add]
    simp [base,entry,Slot.phase,Slot.index,age,period,Deck.period,Train.phase,
      Train.spacing,i,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]
  rw [f,f]
  intro r h
  exact same (a:=r) (fun s l =>
    (q.d.tape.e.armed i _ s (show q.ray j<s by omega)).trans
      (q.d.tape.e.armed i _ s (show q.ray j<s by omega)).symm) _ _ (Int.le_refl _)

theorem restored (j : Nat) :
    ∀ i≥q.ray j, q.edited j i=q.row (q.entry j true) i := by
  obtain ⟨a,_,f⟩ := q.delivered j
  have x : q.row (q.entry j true) (q.ray j)=true := (q.gate (q.first j true)).bit
  have y : q.row (q.entry j false) (q.ray j)=false := (q.gate (q.first j false)).bit
  obtain ⟨b,c⟩ := Pulse.Path.reuse (show
      frame (q.completed j) (q.rest j) (q.ray j)=q.completed j (q.ray j) by rw [f,a,y])
    (y:=replace (q.completed j) (q.ray j) true)
    (by intro i hi;rw [replace,if_neg (by omega)])
  rw [f] at c
  intro i hi
  by_cases e : i=q.ray j
  · rw [e,edited,b,x];simp [replace]
  have h : q.ray j<i := by omega
  exact (c i h).trans ((q.directions j).2 i h).symm

theorem match_out {j s : Nat} {z : Row} (v : q.Valid (.move j true s))
    (e : ∀ i≥q.ray j, z i=q.row (.move j true s) i) :
    q.read z j=q.report (.move j true s) ∧ q.nextTap z j=j ∧
      q.delayFrom z j=q.cost (.move j true s) ∧
      q.written z j=q.written (q.row (.move j true s)) j := by
  let p := Slot.move j true s
  have a : z (q.ray j)=true := (e _ (Int.le_refl _)).trans (q.gate v).bit
  have b : q.row p (q.ray j)=true := (q.gate v).bit
  have c : q.extraBit z j=false := by simp [extraBit,a]
  have w : q.written z j=q.written (q.row p) j := same e 1 _ (Int.le_refl _)
  have m : q.measure z j=q.measure (q.row p) j := by
    have g : (fun i : Nat => z (q.ray j+1+↑i))=(fun i : Nat => q.row p (q.ray j+1+↑i)) :=
      funext (fun i => e _ (by omega))
    rw [measure,measure,g]
  have u : q.delayFrom (q.row p) j=q.cost p := (q.watch v).2.2.2.1
  refine ⟨?_,by simp [nextTap,a],?_,w⟩
  · have f : q.measure (q.row p) j=s := q.measured v
    rw [read,c,m,f,a];rfl
  change q.delayFrom z j=q.cost p
  rw [←u,delayFrom,delayFrom,a,b,c,w]
  simp [extraBit,b]

theorem outward (j k : Nat) (h : k≤2*(q.n+j)) :
    let z := frame (q.edited j) k
    let p := Slot.move j true (q.start j+k)
    q.read z j=q.report p ∧ q.nextTap z j=j ∧ q.delayFrom z j=q.cost p ∧
      q.written z j=q.written (q.row p) j := by
  have a := q.size j
  apply q.match_out (by simp [Valid];omega)
  intro i hi
  rw [same (q.restored j) _ _ hi,row,←add,row]
  have b : q.time (q.entry j true)+k=q.time (.move j true (q.start j+k)) := by
    simp [time,base,entry,age,Slot.index,Slot.phase,Nat.add_assoc]
  rw [b]

theorem iterate_succ {α : Type} (f : α → α) (p : α) (k : Nat) :
    iterateSource f p (k+1)=f (iterateSource f p k) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => exact ih (f p)

theorem redirect (j k : Nat) (h : k≤2*(q.n+j)) :
    let z := frame (q.edited j) k
    let c : Two.Config PC := ⟨.testX,q.n+j,0⟩
    iterateSource q.follow (q.edited j,j) k=(z,j) ∧
      q.read z j=iterateSource (Two.step program) c k := by
  induction k with
  | zero =>
    have a := (q.outward j 0 h).1
    have l := (q.load j).1
    rw [entry] at l
    rw [Nat.add_zero,l] at a
    exact ⟨by rw [Ruler.origin];rfl,a⟩
  | succ k ih =>
    have b : k<2*(q.n+j) := h
    obtain ⟨e,c⟩ := ih (Nat.le_of_lt b)
    obtain ⟨u,v,w,_⟩ := q.outward j k (Nat.le_of_lt b)
    have f := q.size j
    have t : q.start j+k≠q.finish j := by omega
    have ok : q.Valid (.move j true (q.start j+k)) := by simp [Valid];omega
    have a : q.cost (.move j true (q.start j+k))=1 := by
      rw [(q.duration ok).2]
      simp [delay,age,Slot.index,Slot.extra,t]
    constructor
    · rw [iterate_succ,e,follow]
      simp only [v,w,a,add]
    rw [iterate_succ,←c,u,←q.instruction ok,next,if_neg t]
    exact (q.outward j (k+1) h).1

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Track
