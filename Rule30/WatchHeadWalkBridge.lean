import Rule30.WatchHeadWalkGuard

/-!
Follow the physical zero written when the parent acquires its
record. At the next visit it allows the scan through. A separate
one-cell intervention changes this to a stop and reverses both
subsequent bank choices at the child. No amount is assigned to
an intervened future.
-/
namespace Rule30.HeadWalk
open Ruler (frame front)
open HeadContact (Train probe Stops Reaches)

def edit (x : Row) (j : Int) : Row := fun i => if i=j then !x i else x i

def arrival (k h : Nat) := source (send k h true)
def release (k h : Nat) := source (send k h false)

def crossing (k h : Nat) :=
  frame (arrival k h) (train.duration (2*k+2))

def altered (k h : Nat) :=
  frame (edit (crossing k h) (train.ray (2*k+2)))
    (train.spacing (2*k+2)-train.duration (2*k+2))

variable {k h : Nat} {x y : Row}

theorem channel (k h : Nat) : train.Armed (2*k+2) (arrival k h) := by
  rw [arrival,source,sent,size,Nat.mul_succ]
  exact train.armed _ _

theorem time (k : Nat) : train.spacing (2*k+2)=24*size (k+1) := by
  rw [Train.spacing,size,Nat.mul_succ];rfl

theorem next (k h : Nat) :
    release k h=frame (arrival k h) (train.spacing (2*k+2)) := by
  rw [release,arrival,between,time]
  exact (train.forever (send k h true) (size (k+1))).symm

theorem afterWrite (k h : Nat) :
    frame (crossing k h) (train.spacing (2*k+2)-train.duration (2*k+2))=
      release k h := by
  rw [crossing,←Ruler.add,Nat.add_sub_of_le (train.timely _).2.1,next]

theorem replay (k h : Nat) :
    let i := 2*k+2
    crossing k h (train.ray i)=false ∧
    Reaches (release k h) 0 (train.distance i) ∧
    probe (release k h) 0 (train.distance i)=false ∧
    (∀ t,0<t → t<size (k+1) →
      ¬Reaches (source (send k h true+t)) 0 (train.distance i)) := by
  have a := reading k h true
  have b := reading k h false
  refine ⟨a.2.2.2.1,b.1,b.2.2.1,?_⟩
  intro t p u
  change t<2^(2*(k+1)) at u
  rw [Nat.mul_succ] at u
  have v := (train.reuse (n:=send k h true+1) (i:=2*k+2) a.1).2.2 t p u
  rw [source,show send k h true+t+1=send k h true+1+t by omega]
  exact v

theorem redirect (k h : Nat) :
    Stops (altered k h) 0 (train.distance (2*k+2)) ∧
    Rightmost (altered k h) (release k h) (train.ray (2*k+2)) := by
  let i := 2*k+2
  let j := train.ray i
  let z := edit (crossing k h) j
  have top : ∀ r>j,z r=crossing k h r := by
    intro r hr
    rw [show z=edit (crossing k h) j from rfl,edit,if_neg (by omega)]
  have c : crossing k h j=false := (replay k h).1
  have w : z j=true := by
    change edit (crossing k h) j j=true
    rw [edit,if_pos rfl,c];rfl
  obtain ⟨a,d⟩ := (channel k h).transfer (y:=z) top
  have e : Rightmost z (crossing k h) j := ⟨by rw [w,c];decide,top⟩
  have p := front e (train.spacing (2*k+2)-train.duration (2*k+2))
  rw [afterWrite] at p
  exact ⟨⟨a.reaches,d.trans w⟩,p⟩

theorem switched (a : Rightmost x y (train.ray (2*k+2))) (t : Nat) :
    bank (frame x t) k false=(!bank (frame y t) k false) := by
  have p : tag (frame x t) k≠tag (frame y t) k := (front a t).1
  rw [bank,bank,if_neg (by decide),if_neg (by decide),wire,wire]
  exact (show ∀ v w a b : Bool,v≠w → ((v ^^ a) ^^ b)=(!((w ^^ a) ^^ b))
    by decide) _ _ _ _ p

theorem subsequent (k h : Nat) :
    let q := packet h false
    let i := 2*k+2
    bank (frame (altered k h) (24*size k)) k false=
      (!bank (source (first k q)) k false) ∧
    bank (frame (altered k h) (24*(3*size k))) k false=
      (!bank (source (last k q)) k false) ∧
    ∀ t j,train.ray i<j → frame (altered k h) t j=frame (release k h) t j := by
  have a := (redirect k h).2
  dsimp only
  rw [(times k h false).1,(times k h false).2]
  refine ⟨?_,?_,fun t _ d => (front a t).2 _ d⟩
  · rw [show source (send k h false+size k)=frame (release k h) (24*size k)
      from (train.forever (send k h false) (size k)).symm]
    exact switched a _
  rw [show source (send k h false+3*size k)=frame (release k h) (24*(3*size k))
    from (train.forever (send k h false) (3*size k)).symm]
  exact switched a _

end Rule30.HeadWalk
