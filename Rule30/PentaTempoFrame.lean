import Rule30.PentaTempoPair
import Rule30.PentaTempoMove

/-! Every letter uses one directory call. The movement of the carry
and the paired adapters together have one common width and cost. -/
namespace Rule30.Penta.Tempo
set_option Elab.async false
variable {α : Type}

def rest (S : List α) : Tape := List.replicate (4*(depth S+1)) 0
def home (S : List α) (q : Bool) := channel q (rest S)
def turnOut (S : List α) (q : Bool) := signal q++[0]++rest S
def exit (S : List α) (c : Controller α) (q : Bool) (a : α) :=
  if c.last a then turnOut S q else home S (c.move q a)

theorem quiet (S : List α) : turnOut S false=home S false := rfl

theorem loop (S : List α) (q : Bool) :
    0::turnOut S q=home S q++[0] := by
  have h : [0]++rest S=rest S++[0] := by rw [rest,←List.replicate_succ']; rfl
  rw [turnOut,home,channel,List.append_assoc,h,List.cons_append,List.append_assoc]

def choice (c : Controller α) (a : α) := c.wrap a && !c.last a

def action (c : Controller α) (a : α) :=
  let q := c.ok true a
  if c.ok false a && c.ok true a then hold else move q (c.move q a) (c.last a)

theorem actionWidth (c : Controller α) (a : α) : (action c a).length=521 := by
  dsimp only [action]
  split
  · exact moveWidth false false false
  exact moveWidth _ _ _

theorem actionRun (P : Tape) (S : List α) (c : Controller α) (l : Legal c)
    (q : Bool) (a : α) (e : c.ok q a=true) :
    Flow P (home S q) (exit S c q a) (action c a) [] 2970 := by
  have x := (moveRun P q (c.move q a) (c.last a)).follow (Flow.blank P (rest S))
  have t : out q (c.move q a) (c.last a)++rest S=exit S c q a := by
    rw [out,exit]
    split <;> rfl
  rw [t,Nat.add_zero] at x
  have y : action c a=move q (c.move q a) (c.last a) := by
    dsimp only [action]
    split
    · rename_i h
      obtain ⟨m,n⟩ := Bool.and_eq_true _ _ |>.mp h
      obtain ⟨u,v,z⟩ := l a m n
      cases q
      · rw [z,u];rfl
      rw [z,v];rfl
    rename_i h
    have f : c.ok true a=q := by
      cases q
      · rw [e] at h
        cases z : c.ok true a
        · rfl
        rw [z] at h;contradiction
      exact e
    rw [f]
  rw [y]
  exact x

theorem extra (P : Tape) (S : List α) (c : Controller α) (q : Bool) (a : α) :
    Flow P (exit S c q a) (exit S c q a) (threes 5) [] 5 := by
  have y (p : Digit) (i : Tape) : Flow P (p::i) (p::i) (threes 5) [] 5 := by
    have t : send P p (threes 5)=⟨p,[]⟩ := null P p 1
    have h := Flow.head t (Flow.blank P i)
    rw [thirds,Nat.add_zero] at h
    exact h
  rw [exit]
  split
  · cases q <;> exact y _ _
  exact y _ _

def F (S : List α) := beltWidth (rest S).length+527

variable [DecidableEq α]

def wire (S : List α) (c : Controller α) (a : α) := query S (choice c a) a

theorem wireLen (S : List α) (c : Controller α) (a : α) :
    (rest S).length=(wire S c a).length := by
  rw [wire,query,List.length_append,sizePath,address,bits.size,rest,List.length_replicate,
    show (signal (choice c a)).length=4 by cases choice c a <;> rfl]
  omega

def frame (S : List α) (c : Controller α) (a : α) :=
  sleeve (rest S) (wire S c a) ++ [4] ++ sleeve (wire S c a) (rest S) ++
    action c a ++ threes 5

theorem frameWidth (S : List α) (c : Controller α) (a : α) :
    (frame S c a).length=F S := by
  have := (belt _ _ (wireLen S c a)).1
  simp only [frame,List.length_append,List.length_cons,List.length_nil,actionWidth,
    threes,List.length_replicate,F]
  omega

def tape (S : List α) (c : Controller α) (u : List α) := u.flatMap (frame S c)

theorem tapeWidth (S : List α) (c : Controller α) (u : List α) :
    (tape S c u).length=F S*u.length := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [tape,List.flatMap_cons,List.length_append,frameWidth,←tape,ih,List.length_cons,
      Nat.mul_succ,Nat.add_comm]

theorem tapeAdd (S : List α) (c : Controller α) (u v : List α) :
    tape S c (u++v)=tape S c u++tape S c v := List.flatMap_append

theorem tapeEnd (S : List α) (c : Controller α) (u : List α) (e : u≠[]) :
    ∃w, tape S c u=w++[3] := by
  induction u with
  | nil => contradiction
  | cons a u ih =>
    rw [tape,List.flatMap_cons,←tape]
    by_cases h : u=[]
    · rw [h,show tape S c []=[] by rfl,List.append_nil,frame]
      have t (x : Tape) : ∃w,x++threes 5=w++[3] := ⟨x++threes 4,by rw [List.append_assoc];rfl⟩
      exact t _
    obtain ⟨w,t⟩ := ih h
    exact ⟨frame S c a++w,by rw [t,List.append_assoc]⟩

end Rule30.Penta.Tempo
