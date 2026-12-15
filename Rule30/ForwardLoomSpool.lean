import Rule30.ForwardLoomFoldSimulation

/-! Variable-duration prehistories. A previous Queue run consumes
z blocks, writes a tail of 2z−n V tokens, and reaches exactly the
requested input at phase zero. -/
namespace Rule30.ForwardLoom.Spool
open Rotor.Front.Pair.Compass.Pulse (Word)
open Spark.Source (group token tape)
open Cadence (Flags pad writes)

def size (n : Nat) := 58*n
def readSize (N : Nat) := N/58
def births (n z : Nat) := 2*z-n
def flags (s : Word) : Flags := s.map (fun x => (false,x,x))
def pack (s : Word) := pad (flags s)
def lead (n z : Nat) := List.replicate (births n z) true++List.replicate (n-z) false
def remain (n b c : Nat) (s : Word) := pack s++Fold.tail n b c
def input (n b c z : Nat) (s : Word) := remain n b c s++group false (births n z)
def full (n b c z : Nat) (s : Word) := Fold.input n b c (flags (lead n z++s))
def index (n z : Nat) := Fold.index n-4*z

def weight (w : Word) := w.count true

structure Valid (n b z : Nat) (s : Word) : Prop where
  pos : 0<b
  le : b≤n
  high : n<2*z
  low : z≤n
  length : s.length=4*n-b-z
  ones : weight s=3*n-b-2*z

def sample (n b z : Nat) : Word :=
  List.replicate (3*n-b-2*z) true++List.replicate (n+z) false

theorem count (u v : Word) : weight (u++v)=weight u+weight v := List.count_append ..

theorem homogeneous (i j : Nat) :
    weight (List.replicate i true++List.replicate j false)=i := by
  simp [weight,List.count_append]
  induction j with
  | zero => rfl
  | succ j ih => rw [List.replicate_succ,List.count_cons,ih];rfl

theorem active (s : Word) : writes (flags s)=weight s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [flags,List.map_cons,writes]
    unfold flags at ih
    rw [ih]
    cases x <;> simp [Bool.toNat,weight,List.count_cons,Nat.add_comm]

theorem allowed (s : Word) : Fold.clean (flags s) := by
  intro p h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  exact ⟨rfl,id⟩

theorem packed (s : Word) : (pack s).length=4*s.length ∧ weight (pack s)=2*weight s := by
  refine ⟨by rw [pack,Cadence.length,flags,List.length_map],?_⟩
  induction s with
  | nil => rfl
  | cons x s ih =>
    change weight (Cadence.intro4 (false,x,x)++pack s)=_
    rw [count,ih]
    cases x <;> simp [weight,Cadence.intro4,List.count_cons] <;> omega

theorem tokens (p : Bool) (k : Nat) : weight (group p k)=k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [group,count,ih]
    cases p <;> simp [weight,token,List.count_cons,Nat.add_comm]

theorem combine (s r : Word) : pack (s++r)=pack s++pack r := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    change Cadence.intro4 (false,x,x)++pack (s++r)=
      (Cadence.intro4 (false,x,x)++pack s)++pack r
    rw [ih,List.append_assoc]

variable {n b c z : Nat} {s : Word}

theorem recover (n : Nat) : readSize (size n)=n := by unfold readSize size;omega

theorem canonical (p : 0<b) (h : b≤n) (a : n<2*z) (l : z≤n) :
    Valid n b z (sample n b z) := by
  refine ⟨p,h,a,l,?_,homogeneous ..⟩
  rw [sample,List.length_append,List.length_replicate,List.length_replicate];omega

theorem Valid.positive (h : Valid n b z s) : 0<n := Nat.lt_of_lt_of_le h.pos h.le

theorem Valid.width (h : Valid n b z s) : (lead n z).length=z := by
  have := h.low;have := h.high
  rw [lead,List.length_append,List.length_replicate,List.length_replicate,births];omega

theorem Valid.previous (h : Valid n b z s) : Fold.Valid n b (flags (lead n z++s)) := by
  have := h.low;have := h.high;have := h.le
  refine ⟨h.pos,h.le,?_,?_,allowed _⟩
  · rw [flags,List.length_map,List.length_append,h.width,h.length,Fold.count];omega
  rw [active,count,h.ones,lead,homogeneous,births,Fold.active];omega

theorem Valid.bound (h : Valid n b z s) (l : Fold.legal n b c) : c≤n := l.bound n h.previous

end Rule30.ForwardLoom.Spool
