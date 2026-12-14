import Rule30.TransitJunctionCalendar

/-!
A bounded search constructs both observation calendars. There are
sixteen candidate alignments per panel. The decoder takes just the
machine level and the present row. No oracle for choosing witnesses
is needed.
-/
namespace Rule30.Transit.Junction.Compiler
open Ruler Panel
open HeadContact (Train)
open Center (Edge)

def offset (a j : Int) (t : Nat) := (j+2*t-a).toNat
def earliest (a j : Int) := ((a-j+1)/2).toNat

def Candidate (x : Row) (a j : Int) (t : Nat) :=
  j+2*t=a+offset a j t ∧ Driven (frame x t) j (offset a j t)

instance (x : Row) (a j : Int) (t : Nat) : Decidable (Candidate x a j t) := by
  unfold Candidate Driven
  infer_instance

def find (x : Row) (a j : Int) : Nat → Nat
  | 0 => earliest a j
  | k+1 => if Candidate x a j (earliest a j+k) then earliest a j+k else find x a j k

variable {x : Row} {a j : Int} {p n : Nat}

theorem succeeds (h : ∃ t, earliest a j≤t ∧ t<earliest a j+n ∧ Candidate x a j t) :
    Candidate x a j (find x a j n) := by
  induction n with
  | zero => obtain ⟨t,l,u,_⟩ := h;omega
  | succ n ih =>
    rw [find]
    split
    · assumption
    next miss =>
      obtain ⟨t,l,u,v⟩ := h
      have ne : t≠earliest a j+n := fun eq => miss (eq ▸ v)
      exact ih ⟨t,l,by omega,v⟩

theorem matched (e : Edge x a) (f : Far a j) (h : Matches (frame x p) x j) (hp : 0<p) :
    Candidate x a j (find x a j 16) := by
  obtain ⟨s,t,u,v,_,w⟩ := place e f h hp
  have q := s.driven
  rw [u,v] at q
  have k := q.1
  have o : offset a j t=s.r := by unfold offset;omega
  apply succeeds
  refine ⟨t,by unfold earliest;omega,by unfold earliest;omega,?_⟩
  rw [Candidate,o]
  exact ⟨w,q⟩

def receiver (e : Edge x a) (f : Far a j) (h : Matches (frame x p) x j) (hp : 0<p) :
    Port where
  x := frame x (find x a j 16)
  j := j
  r := offset a j (find x a j 16)
  p := p
  driven := (matched e f h hp).2
  returns := by
    have u := h.time (find x a j 16)
    rw [← add,Nat.add_comm,add] at u
    exact u
  enough := long e f h hp

theorem placed (e : Edge x a) (f : Far a j) (h : Matches (frame x p) x j) (hp : 0<p) :
    Placed x a j p (receiver e f h hp) (find x a j 16) :=
  ⟨rfl,rfl,rfl,(matched e f h hp).1⟩

def compile (e : Train) (i : Nat) (hi : 1410050≤i) : Site e i :=
  let f : Far e.site (e.ray i+3) := by have := (e.bounds i).1;unfold Far Train.ray;omega
  let l : Far e.site (e.ray i) := by unfold Far at *;omega
  let h : Matches (frame e.seed (e.spacing i)) e.seed (e.ray i) := (rays e i).2
  let u : Matches (frame e.seed (e.spacing i)) e.seed (e.ray i+3) :=
    fun k v => h k (by omega)
  let s := receiver e.start f u (e.positive i)
  let t := receiver e.start l h (e.positive i)
  ⟨⟨e.seed,e.site,e.ray i,e.spacing i,s,t,find e.seed e.site (e.ray i+3) 16,
    find e.seed e.site (e.ray i) 16,placed e.start f u _,placed e.start l h _⟩,
    rfl,rfl,rfl,rfl,f⟩

def schedule (i : Nat) (hi : 1410050≤i) (x : Row) : Junction.Dates :=
  let f := program x
  (compile (engine f) i hi).choose f x

theorem calibrated (f : Test) (i : Nat) (hi : 1410050≤i) (q : State) :
    let x := seed f i q
    let e := engine (program x)
    let d := schedule i hi x
    read (frame x d.fetch) (e.ray i+3)=q.u ∧ frame x d.issue (e.ray i)=q.bit f ∧
      HeadContact.probe (frame x (clock i)) e.site (e.distance i)=q.bit f := by
  dsimp only [schedule]
  rw [known,seed]
  have h := (compile (engine f) i hi).literal f q
  dsimp only at h
  rw [time,Nat.mul_one] at h
  exact h

end Rule30.Transit.Junction.Compiler
