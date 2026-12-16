import Rule30.PentaTollSwiftBootFIFOOutput

/-! A queue of literal bits, including zeros. The head leaves on
each sweep. Exactly the designated physical lamps are appended.
At each finite cut the pending word can be computed from the
initial word and already emitted lamps alone. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.FIFO
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 900000

def segment (f : Nat → Bool) (i : Nat) : Nat → List Bool
  | 0 => []
  | n+1 => f i::segment f (i+1) n

theorem count (f : Nat → Bool) (i n : Nat) : (segment f i n).length=n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [segment,List.length_cons,ih]

theorem merge (f : Nat → Bool) (i m n : Nat) :
    segment f i (m+n)=segment f i m ++ segment f (i+m) n := by
  induction m generalizing i with
  | zero => rw [Nat.zero_add,segment,Nat.add_zero,List.nil_append]
  | succ m ih =>
    rw [Nat.succ_add,segment,segment,ih,List.cons_append,
      show i+1+m=i+(m+1) by omega]

def pending (trip : Bool) (x : Row) (d j : Nat) :=
  segment (seen x) j (d+(width trip-1)*j)
def queue (trip : Bool) (x : Row) (d : Nat) : Nat → List Bool
  | 0 => segment (seen x) 0 d
  | j+1 => (queue trip x d j).tail ++ segment (pulse trip x) (width trip*j) (width trip)

variable {trip : Bool} {x : Row} {d n : Nat}

theorem Attached.returnSegment (h : Attached trip x d n) (k m : Nat) (l : k+m≤n) :
    segment (seen x) (d+k) m=segment (pulse trip x) k m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => rw [segment,segment,h k (by omega),Nat.add_assoc,ih (k+1) (by omega)]

theorem Attached.order (h : Attached trip x d n) (k : Nat) (l : k≤n) :
    segment (seen x) 0 (d+k)=segment (seen x) 0 d ++ segment (pulse trip x) 0 k := by
  have t := h.returnSegment 0 k (by omega)
  rw [Nat.add_zero] at t
  rw [merge,Nat.zero_add,t]

theorem head (trip : Bool) (x : Row) (d j : Nat) (l : 0<d) :
    pending trip x d j=seen x j::segment (seen x) (j+1) (d+(width trip-1)*j-1) := by
  rw [pending,show d+(width trip-1)*j=d+(width trip-1)*j-1+1 by omega]
  rfl

theorem Attached.next (h : Attached trip x d n) (l : 0<d) (j : Nat)
    (k : width trip*(j+1)≤n) :
    pending trip x d (j+1)=(pending trip x d j).tail ++
      segment (pulse trip x) (width trip*j) (width trip) := by
  let m := d+(width trip-1)*j-1
  have r : d+(width trip-1)*(j+1)=m+width trip := by
    unfold m
    have := size trip
    rw [Nat.mul_succ]
    omega
  have u : j+1+m=d+width trip*j := by
    unfold m
    cases trip <;> simp [width] <;> omega
  rw [head _ _ _ j l,List.tail_cons,pending,r,merge,u,h.returnSegment _ _ (by rwa [←Nat.mul_succ])]

theorem Attached.known (h : Attached trip x d n) (l : 0<d) (j : Nat)
    (k : width trip*j≤n) : queue trip x d j=pending trip x d j := by
  induction j with
  | zero => rw [queue,pending,Nat.mul_zero,Nat.add_zero]
  | succ j ih =>
    rw [queue,ih (by rw [Nat.mul_succ] at k;omega),h.next l j k]

theorem Attached.fifo (h : Attached trip x d n) (l : 0<d) (j : Nat)
    (k : width trip*j≤n) :
    (queue trip x d j).head?=some (run x (417222*j) 220) ∧
    (queue trip x d j).length=d+(width trip-1)*j := by
  rw [h.known l j k]
  constructor
  · rw [head _ _ _ _ l];rfl
  exact count _ _ _

end Rule30.Penta.Toll.Swift.Hold.Boot.FIFO
