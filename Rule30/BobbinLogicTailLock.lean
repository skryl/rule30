import Rule30.BobbinLogicTailCoupled

/-! A possible continuation of the two shared pulses gets trapped in
cursor 4. Words can keep growing there, but their counts stay in a
fifteen-state cycle. These counts exclude a terminal row of five twos. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Pulse.Lock
open Drift (Sends)
open Action (rep)
set_option Elab.async false
set_option maxRecDepth 10000

structure Counts where
  z : Digit
  o : Digit
  t : Digit
  f : Digit
deriving DecidableEq

def empty : Counts := ⟨0,0,0,0⟩
def add (a b : Counts) : Counts := ⟨a.z+b.z,a.o+b.o,a.t+b.t,a.f+b.f⟩

def single (d : Digit) : Counts :=
  ⟨if d=0 then 1 else 0, if d=1 then 1 else 0, if d=2 then 1 else 0, if d=4 then 1 else 0⟩

def count : Tape → Counts
  | [] => empty
  | d::w => add (single d) (count w)

theorem joined (a b : Tape) : count (a++b)=add (count a) (count b) := by
  induction a with
  | nil =>
    simp only [List.nil_append,count,empty,add,show ∀p : Digit,0+p=p by decide]
  | cons x a ih =>
    simp only [List.cons_append,count,ih,add,show ∀i j k : Digit,i+(j+k)=i+j+k by decide]

def step (a : Counts) : Counts := ⟨a.t,a.o+a.f,a.f,a.z⟩

theorem stepAdd (a b : Counts) : step (add a b)=add (step a) (step b) := by
  simp only [step,add]
  rw [show a.o+b.o+(a.f+b.f)=a.o+a.f+(b.o+b.f) from
    (show ∀i j k l : Digit,i+j+(k+l)=i+k+(j+l) by decide) _ _ _ _]

/-- Number of threes in the next row, modulo five, when the current
word has no threes. -/
def drift (p : Digit) (a : Counts) : Digit :=
  if p=0 then a.f else if p=1 then a.o+a.f else
  if p=2 then a.t else if p=3 then a.z else 0

theorem driftAdd (p : Digit) (a b : Counts) :
    drift p (add a b)=drift p a+drift p b := by
  unfold drift add
  split
  · rfl
  split
  · exact (show ∀i j k l : Digit,i+j+(k+l)=i+k+(j+l) by decide) _ _ _ _
  split
  · rfl
  split <;> rfl

def row (p : Digit) (a : Tape) := (send p a).ones

theorem begins (p x : Digit) (h : x≠3) (w : Tape) :
    row p (x::w)=put p x++row p w := by
  rw [row,send.cons,Fifo.next,if_neg h]
  rfl

theorem follows (w : Tape) (h : (3:Digit)∉w) :
    (3:Digit)∉row 4 w ∧ count (row 4 w)=step (count w) := by
  induction w with
  | nil => exact ⟨by decide,rfl⟩
  | cons x w ih =>
    have n : x≠3 := by intro e;apply h;rw [e];simp
    have k := ih (fun t => h (List.mem_cons_of_mem x t))
    have r : (3:Digit)∉put 4 x ∧ count (put 4 x)=step (single x) :=
      (show ∀i : Digit,i≠3 → (3:Digit)∉put 4 i ∧ count (put 4 i)=step (single i)
        by decide +kernel) _ n
    rw [begins 4 x n,joined,count,stepAdd,k.2,r.2]
    exact ⟨by simp only [List.mem_append,not_or];exact ⟨r.1,k.1⟩,rfl⟩

theorem measure (p : Digit) (w : Tape) (h : (3:Digit)∉w) :
    (profile (row p w)).write=drift p (count w) := by
  induction w with
  | nil => exact (show ∀j : Digit,(profile (row j [])).write=drift j (count []) by decide) p
  | cons x w ih =>
    have n : x≠3 := by intro e;apply h;rw [e];simp
    have k := ih (fun t => h (List.mem_cons_of_mem x t))
    have z : (send 0 (put p x)).write=drift p (single x) :=
      (show ∀j i : Digit,i≠3 → (send 0 (put j i)).write=drift j (single i)
        by decide +kernel) p x n
    rw [begins p x n,profile,send.append,count,driftAdd]
    change (send (send 0 (put p x)).write (row p w)).write=_
    rw [Action.translate,z]
    exact congrArg (fun d => drift p (single x)+d) k

def ring : List (Counts × Counts) :=
  [ (⟨4,4,3,2⟩,⟨0,1,1,1⟩), (⟨3,1,2,4⟩,⟨1,2,1,0⟩), (⟨2,0,4,3⟩,⟨1,2,0,1⟩),
    (⟨4,3,3,2⟩,⟨0,3,1,1⟩), (⟨3,0,2,4⟩,⟨1,4,1,0⟩), (⟨2,4,4,3⟩,⟨1,4,0,1⟩),
    (⟨4,2,3,2⟩,⟨0,0,1,1⟩), (⟨3,4,2,4⟩,⟨1,1,1,0⟩), (⟨2,3,4,3⟩,⟨1,1,0,1⟩),
    (⟨4,1,3,2⟩,⟨0,2,1,1⟩), (⟨3,3,2,4⟩,⟨1,3,1,0⟩), (⟨2,2,4,3⟩,⟨1,3,0,1⟩),
    (⟨4,0,3,2⟩,⟨0,4,1,1⟩), (⟨3,2,2,4⟩,⟨1,0,1,0⟩), (⟨2,1,4,3⟩,⟨1,0,0,1⟩) ]

theorem stays : ∀r∈ring, (step r.1,step r.2)∈ring := by decide +kernel
theorem blocked : ∀r∈ring,∀p, drift p r.1=0 → drift p r.2=0 → p=4 := by decide +kernel
theorem live : ∀r∈ring,r.2≠empty ∧ step r.2≠empty := by decide +kernel

def Holds (x y : Tape) := (3:Digit)∉x ∧ (3:Digit)∉y ∧ (count x,count y)∈ring

instance (x y : Tape) : Decidable (Holds x y) := by unfold Holds;infer_instance

variable {x y u s : Tape}

theorem persists (h : Holds x y) : Holds (row 4 x) (row 4 y) := by
  obtain ⟨a,b⟩ := follows x h.1
  obtain ⟨c,d⟩ := follows y h.2.1
  exact ⟨a,c,by rw [b,d];exact stays _ h.2.2⟩

theorem misses (h : Holds x y) (p : Digit) : row p y≠rep [2] 5 := by
  intro m
  have z := (follows y h.2.1).2
  have f : row 4 y=Normal.move (4-p) (row p y) := by
    change Branch.sec y 4=Normal.move (4-p) (Branch.sec y p)
    rw [←Normal.add,show ∀d : Digit,4-d+d=4 by decide]
  rw [f,m] at z
  have v : count (Normal.move (4-p) (rep [2] 5))=empty :=
    (show ∀q : Digit,count (Normal.move (4-q) (rep [2] 5))=empty by decide +kernel) p
  exact (live _ h.2.2).2 (z.symm.trans v)

theorem stable {p : Digit} (h : Sends (p::s) x (p::s) u) :
    (profile x).write=0 ∧ Sends s (row p x) s u := by
  have a := h.1
  rw [Action.act] at a
  have b := (List.cons.inj a).1
  rw [Action.translate] at b
  exact ⟨(show ∀i j : Digit,i+j=i → j=0 by decide) _ _ b,(List.cons.inj a).2,h.2⟩

theorem stuck (h : Holds x y) (d : Sends s x s u) (m : Sends s y s (rep [2] 5)) : False := by
  induction s generalizing x y with
  | nil =>
    have a : y=rep [2] 5 := m.2
    subst y
    exact (live _ h.2.2).1 rfl
  | cons p s ih =>
    have a := (stable d).2
    have b := (stable m).2
    cases s with
    | nil => exact misses h p b.2
    | cons q t =>
      have j := (stable a).1
      have k := (stable b).1
      rw [measure p x h.1] at j
      rw [measure p y h.2.1] at k
      have e : p=4 := blocked _ h.2.2 p j k
      subst p
      exact ih (persists h) a b

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Pulse.Lock
