import Rule30.ForwardLoomHarvestVeto

/-! The raw source has a productive opening 01 and then all the
input letters. There is no 1000 terminator. At least one 0001
is appended in the second sweep. Its 00 and 01 at the *front*
of the third sweep permit reuse of the Seam source lemmas. -/
namespace Rule30.ForwardLoom.Harvest
open Seam

def expand : Word → Word
  | [] => []
  | b::w => b::false::true::false::expand w
def records : Word → Word
  | [] => []
  | b::w => opt b++pad++records w

def full (w : Word) := false::true::w
def source (w : Word) := node false (expand (Harvest.full w))
def steps (w : Word) := 4*(w.length+2)
def age (w : Word) := Harvest.steps w+6
def report (q : Bool) (w : Word) := first q (w++[false])
def command (w : Word) (i : Nat) := Harvest.age w+(count (w++[false]) i+1)

private theorem group (b : Bool) (w z : Word) :
    Path (node false (b::false::true::false::(w++z))) 4
      (node false (w ++ (z++(opt b++pad)))) := by
  constructor
  · cases b <;> simp [after,iterateSource,node,phase,CTS.next,program,opt,pair,pad,List.append_assoc] <;> decide
  intro t l
  match t with
  | 0 => cases b <;> simp [Seam.marked,issued,node,after,iterateSource,phase,program,pair]
  | 1 => cases b <;> exact (show ([] : Word)≠[true,true] by decide)
  | 2 => cases b <;> exact (show pad≠[true,true] by decide)
  | 3 => cases b <;> exact (show ([] : Word)≠[true,true] by decide)
  | _+4 => omega

theorem pass (w z : Word) : Path (node false (expand w++z)) (4*w.length)
    (node false (z++records w)) := by
  induction w generalizing z with
  | nil =>
    simp only [expand,records,List.length_nil,Nat.mul_zero,List.nil_append,List.append_nil]
    exact ⟨rfl,by intro t l;omega⟩
  | cons b w ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,expand,records,←List.append_assoc]
    exact (group b (expand w) z).join (ih _)

theorem sweep (w : Word) : Path (Harvest.source w) (Harvest.steps w)
    (node false (records (Harvest.full w))) := by
  have g := pass (Harvest.full w) []
  rw [List.append_nil,List.nil_append,Harvest.full,List.length_cons,List.length_cons] at g
  exact g

theorem opening (z : Word) :
    Path (node false (pad++pair++pad++z)) 6 (node true (z++loop)) ∧
    issued (after (node false (pad++pair++pad++z)) 3)=loop := by
  refine ⟨⟨?_,?_⟩,rfl⟩
  · simp [after,iterateSource,node,phase,CTS.next,program,pair,pad,List.append_assoc] <;> rfl
  intro t l
  match t with
  | 0 | 1 | 2 | 4 | 5 => exact (show ([] : Word)≠[true,true] by decide)
  | 3 => exact (show loop≠[true,true] by decide)
  | _+6 => omega

theorem records_train (w : Word) : records w++loop=train (w++[false]) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [records,List.append_assoc,ih,List.cons_append,train]

theorem initialIssue (w : Word) :
    issued (after (Harvest.source w) (Harvest.steps w+3))=loop := by
  rw [combine,(sweep w).same]
  exact (opening (records w)).2

theorem ready (w : Word) :
    Path (Harvest.source w) (Harvest.age w) (entry true (w++[false]) 0) := by
  apply (sweep w).join
  have e := (opening (records w)).1
  rw [records_train] at e
  rw [entry,pile,List.append_nil]
  exact e

theorem firstIssue {w : Word} {i : Nat} (h : report true w=some i) :
    i≤w.length+1 ∧ First (Harvest.source w) (command w i) := by
  have e := classify true (w++[false]) 0
  rw [report] at h
  rw [h,Verdict,List.length_append,List.length_singleton] at e
  exact ⟨e.1,(ready w).reports e.2⟩

theorem circulates {w : Word} (h : report true w=none) :
    ∃m,Path (Harvest.source w) (Harvest.age w+(count (w++[false]) (w.length+1)+2))
        (repeatAt m) := by
  have e := classify true (w++[false]) 0
  rw [report] at h
  rw [h,Verdict,List.length_append,List.length_singleton] at e
  obtain ⟨m,k⟩ := e
  exact ⟨m,(ready w).join k⟩

theorem never {w : Word} (h : report true w=none) : Seam.Safe (Harvest.source w) := by
  obtain ⟨m,e⟩ := circulates h
  exact e.silent (forever m)

end Rule30.ForwardLoom.Harvest
