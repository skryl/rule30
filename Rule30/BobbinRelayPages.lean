import Rule30.BobbinRelayTrace
import Rule30.HiddenTileHollySerialEnd

/-!
Two equal-length continuations, installed together. A runtime bit
selects a column. Each pair of letters supplies a fresh table. Three
fixed tables then operate on the stored operands and preserve the
selector for the next pair. Neither gate operands nor answer bits
are supplied to these three tables.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Pages
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Serial (Codebook)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

abbrev Cell := Bool × Bool
structure Program where
  a : Cell
  b : Cell
  data : List Cell

def select (r : Bool) (d : Cell) := if r then d.2 else d.1
def column (s : Program) (r : Bool) := s.data.map (select r)
def initial (s : Program) (r : Bool) := select r s.a && select r s.b
def total (s : Program) (r : Bool) := Finite.total (column s r) (initial s r)
def triple (r h v : Bool) : Value :=
  ⟨4*r.toNat+2*h.toNat+v.toNat,by cases r <;> cases h <;> cases v <;> decide⟩
def address (i : Value) := i.val.testBit 2
def held (i : Value) := i.val.testBit 1
def output (i : Value) := i.val.testBit 0
def store (r z : Bool) := triple r (!z) (!z)
def enter (d : Cell) : Map := fun i =>
  let r := !output i
  triple r true (select r d)
def follow (d : Cell) : Map := fun i =>
  let r := address i
  store r (output i && select r d)
def swap : Map := fun i => triple (!address i) (held i) (output i)
def take (d : Cell) : Map := fun i =>
  let r := !address i
  triple r (held i) (!select r d)
def merge : Map := fun i => triple (address i) true (!(held i && output i))
def invert : Map := fun i => store (address i) (output i)
def finish : Map := fun i => if held i then 0 else 4
def sequence : List Cell → Codebook
  | [] => [swap,finish]
  | d::ds => swap::take d::merge::invert::sequence ds
def tables (s : Program) := enter s.a::follow s.b::sequence s.data
def register (s : Program) (r : Bool) := Serial.value (tables s) (code r)
def one (k : Nat) := 4*k+2

variable {s : Program} {ds : List Cell} {d : Cell} {r z : Bool} {k : Nat}

theorem length (s : Program) : (tables s).length=4*s.data.length+4 := by
  have a (ds : List Cell) : (sequence ds).length=4*ds.length+2 := by
    induction ds with
    | nil => rfl
    | cons d ds ih => simp only [sequence,List.length_cons,ih];omega
  rw [tables,List.length_cons,List.length_cons,a]

theorem width (s : Program) (r : Bool) : (column s r).length=s.data.length := List.length_map _

theorem pins (r h v : Bool) :
    address (triple r h v)=r ∧ held (triple r h v)=h ∧ output (triple r h v)=v := by
  cases r <;> cases h <;> cases v <;> decide

theorem entry (s : Program) (r : Bool) : enter s.a (code r)=triple r true (select r s.a) := by
  have e : (!output (code r))=r := by cases r <;> rfl
  simp only [enter,e]

theorem argument (s : Program) (r : Bool) :
    register s r 1=triple r true (select r s.a) := entry s r

theorem together (s : Program) (r : Bool) :
    follow s.b (triple r true (select r s.a))=store r (initial s r) := by
  rw [follow,(pins _ _ _).1,(pins _ _ _).2.2];rfl

theorem pair (r z : Bool) : swap (store r z)=store (!r) z := by
  cases r <;> cases z <;> rfl

theorem receive (r z : Bool) (d : Cell) :
    take d (store (!r) z)=triple r (!z) (!select r d) := by
  cases r <;> cases z <;> rfl

theorem combine (r z d : Bool) :
    merge (triple r (!z) (!d))=triple r true (z || d) := by
  cases r <;> cases z <;> cases d <;> rfl

theorem save (r z : Bool) : invert (triple r true z)=store r z := by
  cases r <;> cases z <;> rfl

theorem finished (r z : Bool) : finish (store (!r) z)=if z then 4 else 0 := by
  cases r <;> cases z <;> rfl

theorem next (s : Program) (r : Bool) (l : k<s.data.length) :
    total s r (k+1)=(total s r k || select r s.data[k]) := by
  have h : k<(column s r).length := by rw [width];exact l
  have e : letter (column s r) k=select r s.data[k] := by
    rw [letter,column,List.getElem?_map,List.getElem?_eq_getElem l];rfl
  rw [total,Finite.totalNext h,e]

theorem feed (s : Program) (r : Bool) (l : k≤s.data.length) (j : Nat) :
    register s r (one k+j)=
      Serial.value (sequence (s.data.drop k)) (store r (total s r k)) j := by
  induction k generalizing j with
  | zero =>
    have a : total s r 0=initial s r := by simp [total,Finite.total]
    rw [register,show one 0+j=j+2 by unfold one;omega,Serial.value,tables,List.take_succ_cons,
      List.take_succ_cons,eval,eval,entry,together,List.drop_zero,a]
    rfl
  | succ k ih =>
    have u : k<s.data.length := l
    rw [show one (k+1)+j=one k+(j+4) by unfold one;omega,ih (by omega),
      List.drop_eq_getElem_cons u,sequence,Serial.value,List.take_succ_cons,List.take_succ_cons,
      List.take_succ_cons,List.take_succ_cons,eval,eval,eval,eval,pair,receive,combine,save,
      next s r u]
    rfl

theorem heads (s : Program) (r : Bool) (l : k≤s.data.length) :
    register s r (one k)=store r (total s r k) ∧
    register s r (one k+1)=store (!r) (total s r k) := by
  have a := feed s r l 0
  have b := feed s r l 1
  rw [Nat.add_zero] at a
  refine ⟨a.trans (by rw [Serial.value,List.take_zero];rfl),?_⟩
  rw [b,Serial.value]
  cases s.data.drop k <;> rw [sequence,List.take_succ_cons,eval,pair,List.take_zero] <;> rfl

theorem data (s : Program) (r : Bool) (l : k<s.data.length) :
    register s r (one k+2)=triple r (!total s r k) (!select r s.data[k]) ∧
    register s r (one k+3)=triple r true (total s r (k+1)) := by
  have u := Nat.le_of_lt l
  rw [feed s r u,feed s r u,List.drop_eq_getElem_cons l,sequence]
  simp only [Serial.value,List.take_succ_cons,List.take_zero,eval,pair,receive,combine,next s r l,and_true]

theorem terminal (s : Program) (r : Bool) :
    register s r (tables s).length=if total s r s.data.length then 4 else 0 := by
  rw [length,show 4*s.data.length+4=one s.data.length+2 by unfold one;omega,
    feed s r (Nat.le_refl _),List.drop_length,sequence]
  simp only [Serial.value,List.take_succ_cons,List.take_zero,eval,pair,finished]

theorem trace (s : Program) (r : Bool) (k : Nat) : address (store r (total s r k))=r :=
  (pins _ _ _).1

end Rule30.ForwardLoom.Bobbin.Relay.Pages
