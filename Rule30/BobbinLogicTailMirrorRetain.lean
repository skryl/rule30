import Rule30.BobbinLogicTailMirrorRaw

/-! Every surviving marker on the growing branch keeps its value.
The same unbounded age is written before each one, including on an
arbitrary late return to this three-sweep frame. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def Payload (d : Digit) := d=0 ∨ d=2 ∨ d=4
instance (d : Digit) : Decidable (Payload d) := by unfold Payload;infer_instance

def tagAt (n : Nat) (d : Digit) : Tape := List.replicate n 1 ++ [d]
def memory (n : Nat) (w : Tape) := w.flatMap (tagAt n)
def recover (w : Tape) := w.filter (· != 1)

variable {w : Tape} {d : Digit}

theorem pad (h : Payload d) (n : Nat) :
    Over (Safe 4) (tagAt n d) ∧ (tagAt n d).flatMap burst=tagAt (n+1) d ∧
      recover (tagAt n d)=[d] := by
  have a := (show ∀d,Payload d → Safe 4 d ∧ d≠1 by decide) d h
  induction n with
  | zero => simp [tagAt,Over,a.1,burst,a.2,recover]
  | succ n ih =>
    have e (m : Nat) : tagAt (m+1) d=1::tagAt m d := by rw [tagAt,List.replicate_succ];rfl
    obtain ⟨l,r,q⟩ := ih
    rw [e, e (n+1),List.flatMap_cons,r]
    exact ⟨fun i t => (List.mem_cons.mp t).elim
      (fun z => by subst i;decide) (fun z => l _ z),rfl,by simpa [recover] using q⟩

theorem advance (h : Over Payload w) (n : Nat) :
    Over (Safe 4) (memory n w) ∧ (memory n w).flatMap burst=memory (n+1) w ∧
      recover (memory n w)=w ∧ (memory n w).length=(n+1)*w.length := by
  induction w with
  | nil => simp [Over,memory,recover]
  | cons d w ih =>
    obtain ⟨l,r,q⟩ := pad (h d (List.mem_cons_self ..)) n
    obtain ⟨u,v,x,y⟩ := ih (fun i t => h i (List.mem_cons_of_mem _ t))
    rw [memory,List.flatMap_cons,←memory]
    refine ⟨l.join u,?_,?_,?_⟩
    · rw [List.flatMap_append,r,v];rfl
    · rw [recover,List.filter_append,←recover,←recover,q,x];rfl
    rw [List.length_append,y,tagAt,List.length_append,List.length_replicate,
        List.length_cons,List.length_cons,Nat.mul_succ]
    simp;omega

theorem age (h : Over Payload w) (n : Nat) :
    turns ⟨4,w⟩ (3*n)=⟨4,memory n w⟩ := by
  induction n with
  | zero =>
    have f (v : Tape) : memory 0 v=v := by
      induction v with
      | nil => rfl
      | cons i v ih => rw [memory,List.flatMap_cons,←memory,ih];rfl
    rw [f];rfl
  | succ n ih => rw [Nat.mul_succ,turns.add,ih,triple (advance h n).1,(advance h n).2.1]

theorem marks (x y : Word) :
    Over Payload (west x++(east y).map (shift 4)) := by
  apply Over.join
  · exact fun d e => (show ∀d,West d → Payload d by decide) d (westOK x d e)
  intro i h
  obtain ⟨d,e,rfl⟩ := List.mem_map.mp h
  have z : d=2 ∨ d=3 := by
    cases y with
    | nil => exact .inl (List.mem_singleton.mp e)
    | cons b y =>
      rw [east] at e
      rcases List.mem_append.mp e with l|r
      · cases b <;> simp [eastMark] at l
        exact .inl l
      obtain ⟨t,_,g⟩ := List.mem_flatMap.mp r
      exact (show ∀t d,d∈eastCode t → d=2 ∨ d=3 by decide) t d g
  rcases z with rfl|rfl <;> decide

theorem present {x y : Word} (l : order x y=.gt) :
    Over Payload (turns (board (frame x) (frame y)) (time x y)).ones := by
  induction x generalizing y with
  | nil => cases y <;> contradiction
  | cons a x ih =>
    cases y with
    | nil => rw [frame,frame,time,pop];exact marks _ _
    | cons b y =>
      rw [time,frame,frame]
      by_cases g : a=b
      · subst b
        rw [if_pos rfl,show 4=2+2 by rfl,turns.add,turns.add,same,same]
        cases a <;> exact ih l
      rw [if_neg g,show 4=2+2 by rfl,turns.add,same,pop]
      cases a <;> cases b <;> first | contradiction | exact marks _ _

theorem retained {x y : Word} (l : order x y=.gt) (n : Nat) :
    let s := read (input x y) (atDecision x y)
    let t := turns s (3*n)
    t=⟨4,memory n s.ones⟩ ∧ recover t.ones=s.ones ∧
      t.ones.length=(n+1)*s.ones.length := by
  have e := (greater l).1
  have g : Over Payload (read (input x y) (atDecision x y)).ones := by
    rw [atDecision,Fifo.exact,install]
    exact present l
  cases z : read (input x y) (atDecision x y) with
  | mk p v =>
    rw [z] at e g
    change p=4 at e
    subst p
    dsimp only
    rw [age g]
    exact ⟨rfl,(advance g n).2.2⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror
