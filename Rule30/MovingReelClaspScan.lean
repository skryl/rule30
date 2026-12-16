import Rule30.MovingReelClaspHeader

/-!
The data port can count from the first header it receives. The
finite reader uses two fixed sites and a constant sampling interval.
Only the four-cell detector is used to signal a halt.
-/
namespace Rule30.MovingReel.Clasp
open Ballot (seed Code Marked Pins)
open Needle (word)

def port (z : Row) := if run z 132 5 then some (run z 132 3) else none

def scan (z : Row) : Nat → Code
  | 0 => []
  | n+1 => port z :: scan (run z 143) n

variable {z : Row} {b : Option Bool} {n k m : Nat}

theorem pins (h : Pins z b) : port z=b := by
  rw [port,h.1,h.2]
  cases b <;> rfl

theorem split (z : Row) (n k : Nat) :
    scan z (n+k)=scan z n++scan (run z (143*n)) k := by
  induction n generalizing z with
  | zero => simp [scan,run]
  | succ n ih =>
    rw [Nat.succ_add,scan,scan,ih,Nat.mul_succ,Nat.add_comm (143*n),run_add]
    rfl

theorem amount (z : Row) (n : Nat) : (scan z n).length=n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [scan,List.length_cons,ih]

theorem extend (u v : Code) (h : seek u+3≤u.length) :
    seek (u++v)=seek u := by
  induction u with
  | nil => simp at h
  | cons b u ih =>
    have g : 3≤(b::u).length := by omega
    have d : (b::u++v).take 3=(b::u).take 3 := List.take_append_of_le_length g
    rw [List.cons_append] at d
    rw [List.cons_append,seek,seek,d]
    rw [seek,List.length_cons] at h
    split
    · rfl
    rename_i e
    rw [if_neg e] at h
    rw [ih (by omega)]

theorem chart (u v : Code) (h : Marked z (seed (u++v))) :
    scan z u.length=u := by
  induction u generalizing z with
  | nil => rfl
  | cons b u ih =>
    rw [List.cons_append] at h
    rw [List.length_cons,scan,pins (Ballot.Marked.read h),ih h.next.1]

theorem liveChart (u v : Code) (f : First u k true) :
    scan (seed (u++v)) u.length=u := by
  obtain ⟨w,rfl⟩ := f
  induction k with
  | zero =>
    change scan (seed (some true::(w++v))) (w.length+1)=some true::w
    rw [scan,seed,pins (Ballot.read ..),Ballot.push,chart w v (Ballot.set (Ballot.clear _))]
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,List.cons_append,List.length_cons,scan,seed,
      pins (Ballot.read ..),Ballot.push,Ballot.blank (Ballot.clear _)]
    exact congrArg (none::·) ih

variable (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem synchronizes (a : ¬Two.stopped p (Two.step p s)) (k : Nat) :
    seek (scan (row p (word s)) ((word s).length+2+k))=(gate p (word s)).length := by
  have e : offer (p (Two.step p s).pc)=true := by
    unfold Two.stopped at a
    cases h : p (Two.step p s).pc <;> first | rfl | contradiction
  have g := priority p s
  rw [e] at g
  rw [show (word s).length+2+k=(gate p (word s)).length+(header.length+k) by
    have := duration p s;change _=_+(3+k);omega,split,
    show scan (row p (word s)) (gate p (word s)).length=gate p (word s) from
      liveChart _ (header++message p (word s)) g,
    split,chart _ _ (protectedRun p s a),locate]

theorem firstHeader (a : ¬Two.stopped p (Two.step p s)) (n : Nat) :
    seek (scan (row p (word s)) n)+3≤n ↔ (word s).length+2≤n := by
  have d := duration p s
  constructor
  · intro h
    have f := synchronizes p s a n
    rw [Nat.add_comm,split,extend _ _ (by rw [amount];exact h)] at f
    omega
  intro h
  have f := synchronizes p s a (n-((word s).length+2))
  rw [Nat.add_sub_of_le h] at f
  omega

end Rule30.MovingReel.Clasp
