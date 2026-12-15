import Rule30.ForwardLoomForgePins

/-! The actual cyclic tag table (11,01). The event is issuing
the reserved appendant 11, regardless of the contents of the
initial tape. A one in the other slot writes 01. -/
namespace Rule30.ForwardLoom.Forge
open CTS

abbrev Word := List Bool
def table : Program := ⟨2,by decide,fun i => [decide (i.val=0),true]⟩
abbrev State := Config table

def slot (k : Nat) := decide (k%2=0)
def stage (k : Nat) (w : Word) : State := ⟨⟨k%2,by change _<2;omega⟩,w⟩
def start (w : Word) := initial table w
def epoch (w : Word) (k : Nat) := iterateSource CTS.next (start w) k

def emitted (c : State) : Word :=
  if c.tape.head?=some true then table.rules c.phase else []

def marked (c : State) := emitted c=[true,true]
def jobs (k : Nat) : Word → Word
  | [] => []
  | b::w => issue (slot k) b ++ jobs (k+1) w

variable (k : Nat) (b : Bool) (w v : Word)

theorem emittedAt : emitted (stage k (b::w))=issue (slot k) b := by
  cases b <;> rfl

theorem command : CTS.next (stage k (b::w))=stage (k+1) (w ++ issue (slot k) b) := by
  have e : (k%2+1)%2=(k+1)%2 := by omega
  cases b <;> simp [stage,CTS.next,table,issue,slot,e]

theorem pass : iterateSource CTS.next (stage k (w++v)) w.length=
    stage (k+w.length) (v++jobs k w) := by
  induction w generalizing k v with
  | nil => simp [iterateSource,jobs]
  | cons b w ih =>
    rw [List.cons_append,List.length_cons,iterateSource,command, List.append_assoc,
      ih,jobs,List.append_assoc,show k+1+w.length=k+(w.length+1) by omega]

theorem during (i : Nat) (h : i≤w.length) :
    epoch w i=stage i (w.drop i ++ jobs 0 (w.take i)) := by
  have e := pass 0 (w.take i) (w.drop i)
  rw [List.take_append_drop,List.length_take,Nat.min_eq_left h,Nat.zero_add] at e
  exact e

theorem present (i : Nat) (h : w[i]?=some b) :
    emitted (epoch w i)=issue (slot i) b := by
  obtain ⟨u,rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [during _ _ (by omega),List.drop_eq_getElem_cons u,List.cons_append,emittedAt]

theorem done : epoch w w.length=stage w.length (jobs 0 w) := by
  rw [during _ _ (by omega),List.drop_length,List.nil_append,List.take_length]

theorem length_jobs : (jobs k w).length % 2=0 := by
  induction w generalizing k with
  | nil => rfl
  | cons b w ih =>
    rw [jobs,List.length_append]
    specialize ih (k+1)
    cases b <;> simp only [issue,if_false,if_true,Bool.false_eq_true,
      List.length_nil,List.length_cons] <;> omega

theorem jobs_append : jobs k (w++v)=jobs k w ++ jobs (k+w.length) v := by
  induction w generalizing k with
  | nil => simp [jobs]
  | cons b w ih =>
    rw [List.cons_append,jobs,jobs,ih,List.append_assoc,List.length_cons,
      show k+1+w.length=k+(w.length+1) by omega]

end Rule30.ForwardLoom.Forge
