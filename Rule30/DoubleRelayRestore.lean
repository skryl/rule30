import Rule30.DoubleRelaySignedAlarm

/-!
A single raw register bit is debited, restored, debited and restored again.
At either of the first two writes, flipping the bit can steer the outgoing
borrow while leaving all waiting instructions and higher digits intact.
-/
namespace Rule30.Two.SignedRelay.Restore
open Routing Routing.Op Packet Plan.Packed Ruler

def word (d : Bool) := 72079+131072*d.toNat
def digit (d : Bool) : Op := ⟨11,18,word d,9⟩
def code (q : Bool) := if q then 216 else 0
def Signal (x : Row) (q : Bool) := Has x 0 10 (code q)
def view (x : Row) : Row := fun i => x (i-18)
def next (x : Row) : Row := fun i => run x 11 (i-7)
def ray (t : Nat) (x : Row) : Bool := run x t (t-1)
def borrow (q d : Bool) := q && !d

inductive Cut where
  | plain
  | debit
  | restored
  deriving Repr, DecidableEq

def Cut.date (e : Cut) : Nat := if e=.restored then 3 else 2
def Cut.change (e : Cut) := decide (e≠.plain)
def Cut.allowed (e : Cut) (q : Bool) := e=.restored → q=true
def Cut.effective (e : Cut) (d : Bool) := d ^^ e.change
def slice (x : Row) (e : Cut) := frame (view x) e.date
def cut (x : Row) (e : Cut) := if e.change then Recurrent.toggle (slice x e) 17 else slice x e
def resume (x : Row) (e : Cut) (t : Nat) := frame (cut x e) (t-e.date)

theorem safe (d : Bool) : (digit d).Safe := by
  cases d <;> constructor <;> decide +kernel

theorem origin (x : Row) (t : Nat) : frame (view x) t 17=ray t x := by
  unfold frame view ray
  rw [Recurrent.translate]
  congr 1;omega

theorem arrived (x : Row) : frame (view x) 11=next x := by
  funext i
  unfold frame view next
  rw [Recurrent.translate]
  congr 1;omega

theorem ordinary (x : Row) (t : Nat) (h : 2≤t) : resume x .plain t=frame (view x) t := by
  change frame (frame (view x) 2) (t-2)=_
  rw [←Ruler.add,Nat.add_sub_of_le h]

private def raw (d q : Bool) (v : Fin 16) := join 1 18 (word d) (join 1 10 (code q) v.val)
private def revised (e : Cut) (a : Nat) :=
  let u := evolve a e.date
  if e.change then u ^^^ (1 <<< 17) else u
private def compute (e : Cut) (a t : Nat) := evolve (revised e a) (t-e.date)

set_option maxHeartbeats 3000000 in
private theorem table (d q : Bool) (v : Fin 16) (e : Cut) (ok : e.allowed q) :
    let a := raw d q v
    (evolve a 2).testBit 17=(d ^^ q) ∧
    (evolve a 3).testBit 17=d ∧
    (compute e a 4).testBit 17=(e.effective d ^^ q) ∧
    (compute e a 5).testBit 17=e.effective d ∧
    agree 2 (compute e a 10) (evolve a 10)=true ∧
    agree 10 (compute e a 11) (code (borrow q (e.effective d)))=true := by
  cases e <;> cases q <;> first | exact absurd (ok rfl) (by decide) | (clear ok;decide +revert +kernel)

private theorem walk {x : Row} {n a m : Nat} (h : Has x 0 n a) (t : Nat) (b : m+2*t≤n) :
    Has (frame x t) 0 m (evolve a t) := by
  intro i hi
  rw [(h.after t b) i hi,frame]
  congr 1;omega

variable {x y : Row} {a : Nat} {q d : Bool} {e : Cut}

private theorem cutPrefix (h : Has (view x) 0 32 a) (e : Cut) :
    Has (cut x e) 0 (32-2*e.date) (revised e a) := by
  have p := walk h (m:=32-2*e.date) e.date (by cases e <;> decide)
  unfold cut revised
  dsimp only
  split
  · exact Recurrent.changed p 17
  · exact p

private theorem coast (h : Has (view x) 0 32 a)
    (ok : agree 2 (compute e a 10) (evolve a 10)=true) :
    LeftEq (resume x e 11) (next x) := by
  have s := (walk (cutPrefix h e) (m:=2) (10-e.date) (by cases e <;> decide)).replace
    (m:=2) (by decide) ok
  have t := walk h (m:=2) 10 (by decide)
  have equal (i : Int) (l : i<2) : resume x e 10 i=frame (view x) 10 i := by
    by_cases m : i<0
    · have v : e.date=2 ∨ e.date=3 := by cases e <;> decide
      rw [resume,show frame (view x) 10=frame (slice x e) (10-e.date) by
        rw [slice,←Ruler.add,Nat.add_sub_of_le (by omega)]]
      apply light_cone
      intro j _ hj
      rw [cut]
      split
      · rw [Recurrent.toggle,if_neg (by omega)]
      · rfl
    have b := (s i.toNat (by omega)).symm.trans (t i.toNat (by omega))
    rw [show (0:Int)+↑i.toNat=i by omega] at b
    exact b
  intro i hi
  rw [resume,←arrived,show 11-e.date=10-e.date+1 by cases e <;> decide,
    Ruler.add,show 11=10+1 from rfl,Ruler.add]
  apply light_cone
  intro k _ hk
  exact equal k (by omega)

theorem advance (h : LeftEq x ((digit d).load y)) (p : Signal x q) (ok : e.allowed q) :
    ray 0 x=d ∧ ray 2 x=(d ^^ q) ∧ ray 3 x=d ∧
    resume x e 4 17=(e.effective d ^^ q) ∧ resume x e 5 17=e.effective d ∧
    LeftEq (resume x e 11) y ∧ Signal (resume x e 11) (borrow q (e.effective d)) := by
  obtain ⟨j,b⟩ := readied (safe d) h
  have u : (digit d).turn x=next x := by
    funext i
    change run x 11 (i+11-18)=run x 11 (i-7)
    congr 1;omega
  rw [u] at b
  have l : Has x (-18) 18 (word d) := j
  let v : Fin 16 := ⟨pack (fun i => x (10+i)) 4,pack_lt _ _⟩
  have r : Has x 10 4 v.val := by intro i hi;simp [v,pack_bit,hi]
  have i : Has (view x) 0 32 (raw d q v) := by
    intro k hk
    rw [view,show (0:Int)+k-18= -18+k by omega]
    exact l.append (Has.append p r) k hk
  obtain ⟨a,f,g,t,c,z⟩ := table d q v e ok
  have edited := cutPrefix i e
  rw [←origin x 2,←origin x 3]
  refine ⟨(l 17 (by decide)).symm.trans (by cases d <;> rfl),
    ((walk i 2 (m:=18) (by decide)) 17 (by decide)).symm.trans a,
    ((walk i 3 (m:=18) (by decide)) 17 (by decide)).symm.trans f,
    ((walk edited (4-e.date) (m:=18) (by cases e <;> decide)) 17 (by decide)).symm.trans g,
    ((walk edited (5-e.date) (m:=18) (by cases e <;> decide)) 17 (by decide)).symm.trans t,
    (coast i c).trans b,?_⟩
  exact (walk edited (11-e.date) (m:=10) (by cases e <;> decide)).replace (by decide) z

end Rule30.Two.SignedRelay.Restore
