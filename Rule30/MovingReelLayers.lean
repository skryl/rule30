import Rule30.MovingReelHolly

/-! Supply fresh Rule 110 values from raw source symbols. Each map
in a four-map sequence depends on just one source symbol. The two
old digits are preserved until the new triple is physically present. -/
namespace Rule30.MovingReel
open HiddenTile

def touch (f : Bool → Bool) : Holly.Map := fun i =>
  digits (i.val.testBit 2) (i.val.testBit 1) (f (i.val.testBit 0))

def insert (a b c : Bool) : List Holly.Map :=
  [touch (fun _ => a),touch (fun z => z || !c),
   touch (fun z => z && b),touch (fun z => z ^^ c)]

def advance : Holly.Map := fun i =>
  let a := i.val.testBit 2
  let b := i.val.testBit 1
  let c := i.val.testBit 0
  digits b c (rule a b c)

theorem insert.eval (a b c u v w : Bool) :
    Holly.eval (insert a b c) (digits u v w) = digits u v (rule a b c) :=
  by decide +revert +kernel

theorem advance.eval (a b c : Bool) :
    advance (digits a b c)=digits b c (rule a b c) := by decide +revert

def grow (a b c : Bool) : List Holly.Map := insert a b c ++ [advance]

theorem grow.eval (a b c u v w : Bool) :
    Holly.eval (grow a b c) (digits u v w) =
      digits v (rule a b c) (rule u v (rule a b c)) := by
  change advance (Holly.eval (insert a b c) (digits u v w))=_
  rw [insert.eval,advance.eval]

abbrev Source := Nat → Bool × Bool × Bool

def letters (w : Nat → Bool) : Source := fun k => (w k,w (k+1),w (k+2))

def value (s : Source) (k : Nat) : Bool := rule (s k).1 (s k).2.1 (s k).2.2

def result (s : Source) (k : Nat) : Bool := rule (value s k) (value s (k+1)) (value s (k+2))

def block (s : Source) (k : Nat) := grow (s k).1 (s k).2.1 (s k).2.2

def feed (s : Source) : Nat → Nat → List Holly.Map
  | _,0 => []
  | k,n+1 => block s k ++ feed s (k+1) n

def prepare (s : Source) (n : Nat) (y : Row) := Holly.loadAll (feed s 1 (n+1)) y

theorem feed.length (s : Source) (k n : Nat) : (feed s k n).length=5*n := by
  induction n generalizing k with
  | zero => simp [feed]
  | succ n ih =>
    rw [feed,List.length_append,ih,show (block s k).length=5 by rfl]
    omega

theorem feed.split (s : Source) (k n m : Nat) :
    feed s k (n+m)=feed s k n ++ feed s (k+n) m := by
  induction n generalizing k with
  | zero => simp [feed]
  | succ n ih =>
    rw [Nat.succ_add,feed,ih,feed,List.append_assoc]
    rw [show k+1+n=k+(n+1) by omega]

theorem joinEval (fs gs : List Holly.Map) (i : Holly.Value) :
    Holly.eval (fs++gs) i=Holly.eval gs (Holly.eval fs i) := by
  induction fs generalizing i with
  | nil => rfl
  | cons f fs ih => exact ih (f i)

theorem feed.eval (s : Source) (k : Nat) :
    ∃ w, Holly.eval (feed s 1 (k+1)) (inlet (value s 0)) =
      digits (value s k) (value s (k+1)) w := by
  induction k with
  | zero =>
    refine ⟨rule true (value s 0) (value s 1),?_⟩
    rw [feed,feed,List.append_nil,block,inlet,grow.eval]
    rfl
  | succ k ih =>
    obtain ⟨w,h⟩ := ih
    refine ⟨result s k,?_⟩
    rw [feed.split s 1 (k+1) 1,joinEval,h,feed,feed,List.append_nil,
      show 1+(k+1)=k+2 by omega,block,grow.eval]
    rfl

def sample (x : Row) (n : Nat) := Recurrent.frame x (792*n)

def Read (x : Row) (a b c : Bool) := x 4=a ∧ x 6=b ∧ x 7=c

theorem observed {x y : Row} {a b c : Bool} (h : Holly.Packet x y (digits a b c)) :
    Read x a b c := by
  have g := Holly.Packet.cells h
  cases a <;> cases b <;> cases c <;> exact g

def slot (k : Nat) := 5*(k+1)+4

theorem visit {s : Source} {n k : Nat} {x y : Row}
    (h : Holly.Packet x (prepare s n y) (inlet (value s 0))) (l : k<n) :
    Read (sample x (slot k)) (value s k) (value s (k+1)) (value s (k+2)) ∧
    Read (sample x (slot k+1)) (value s (k+1)) (value s (k+2)) (result s k) := by
  obtain ⟨w,q⟩ := feed.eval s k
  let p := insert (s (k+2)).1 (s (k+2)).2.1 (s (k+2)).2.2
  let fs := feed s 1 (k+1) ++ p
  let gs := feed s (k+3) (n-k-1)
  have f : feed s 1 (n+1)=fs ++ (advance::gs) := by
    rw [show n+1=(k+1)+((n-k-1)+1) by omega,feed.split,show 1+(k+1)=k+2 by omega,
      feed.eq_2 s (k+2) _,block,grow,List.append_assoc,List.append_assoc]
    rfl
  have c : fs.length=slot k := by
    rw [show fs=feed s 1 (k+1) ++ p by rfl,List.length_append,feed.length]
    rfl
  have m : Holly.eval fs (inlet (value s 0)) =
      digits (value s k) (value s (k+1)) (value s (k+2)) := by
    rw [show fs=feed s 1 (k+1) ++ p by rfl,joinEval,q]
    exact insert.eval _ _ _ _ _ _
  unfold prepare at h
  rw [f] at h
  have a := Holly.execute (fs:=fs) (gs:=advance::gs) h
  rw [c,m] at a
  refine ⟨observed a,?_⟩
  have b := Holly.Packet.run (f:=advance) (y:=Holly.loadAll gs y) a
  rw [advance.eval,←Recurrent.frame_add,←Nat.mul_succ] at b
  exact observed b

end Rule30.MovingReel
