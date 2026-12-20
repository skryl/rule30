import Rule30.BobbinLogicTailBoundaryBalance

/-! Only the running weight determines when the next packet is inserted.
There is no copy count, delayed bit, or generation clock in the update. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.MeterPort.Balance
open HiddenTile.Ivy.Fifo (Word)
open Action (rep)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

structure Cell where
  stage : PC
  gauge : Token
  queue : Word

def enter (x : Machine) : Cell := ⟨x.1.pc,full x.1.pc x.1.pos,x.2⟩

def finish (i : PC) (s : Token) (w : Word) : Cell :=
  if s.count=0 then ⟨i+1,full (i+1) s.pos,w++lows (delta i)⟩ else ⟨i,s,w⟩

def next : Cell → Cell
  | ⟨i,s,[]⟩ => ⟨i,s,[]⟩
  | ⟨i,s,b::w⟩ => finish i (move i s b) (w++if b then birth s.pos else [])

def alert (i : PC) (s : Token) := decide (s.count=0 ∧ i=1 ∧ s.pos≠4)
def report : Cell → Bool
  | ⟨_,_,[]⟩ => false
  | ⟨i,s,b::_⟩ => alert i (move i s b)

def run (x : Cell) : Nat → Cell
  | 0 => x
  | n+1 => run (next x) n

theorem run.add (x : Cell) (m n : Nat) : run x (m+n)=run (run x m) n := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add,run]
  | succ m ih => rw [Nat.succ_add,run,ih];rfl

theorem allowed {i : PC} {s r : Token} {b : Bool} {w : Word}
    (h : feed i s (b::w)=some r) : within i s b=true := by
  rw [feed] at h
  split at h
  · assumption
  · contradiction

theorem positive {i : PC} {s r : Token} {w : Word} (h : feed i s w=some r)
    (l : 0<w.length) : s.count≠0 := by
  cases w with
  | nil => contradiction
  | cons a w =>
    have v := allowed h
    simp only [within,Bool.and_eq_true,decide_eq_true_eq] at v
    exact Nat.ne_of_gt v.1.1

theorem cross {i : PC} {s r : Token} {w : Word} (h : feed i s w=some r)
    (l : 0<w.length) (u : Word) :
    run ⟨i,s,w++u⟩ w.length=finish i r (u++children (scan s.pos w).ones) ∧
    ∀j,j<w.length → (report (run ⟨i,s,w++u⟩ j)=true ↔ j+1=w.length ∧ alert i r=true) := by
  induction w generalizing s u with
  | nil => contradiction
  | cons b w ih =>
    have c := allowed h
    rw [feed,if_pos c] at h
    cases w with
    | nil =>
      rw [feed,Option.some.injEq] at h
      subst r
      constructor
      · cases b <;> simp [run,next,scan,pre,children]
      · intro j l
        have : j=0 := by simp at l;omega
        simp [this,run,report]
    | cons a w =>
      have z := positive h (by simp)
      let v := u++if b then birth s.pos else []
      have k : next ⟨i,s,(b::a::w)++u⟩=⟨i,move i s b,(a::w)++v⟩ := by
        simp [next,finish,z,v,List.append_assoc]
      obtain ⟨c,t⟩ := ih h (by simp) v
      constructor
      · rw [List.length_cons,run,k,c,scan]
        cases b <;> simp [v,move,scan,pre,children,List.append_assoc]
      · intro j g
        cases j with
        | zero => simp [run,report,alert,z]
        | succ j =>
          rw [run,k,t j (by simp at g ⊢;omega),List.length_cons]
          simp

def target (x : Machine) := x.1.pc=1 ∧ (scan x.1.pos x.2).write≠4
def Valid (x : Machine) := Aligned x ∧ x.1.age=10 ∧ Armed x.2
def Clear (x : Machine) := Valid x ∧ ¬target x

theorem valid {x : Machine} {i : PC} {s : State} (a : Aligned x) (h : At x i s) :
    Valid x := ⟨a,h.age,h.armed⟩

theorem Valid.length {x : Machine} (h : Valid x) : 0<x.2.length := by
  obtain ⟨w,d,_,e⟩ := h.2.2
  simp [e,lows];omega

theorem contact {x : Machine} (h : Valid x) :
    run (enter x) x.2.length=enter (period x) ∧
    ∀j,j<x.2.length → (report (run (enter x) j)=true ↔ j+1=x.2.length ∧ target x) := by
  obtain ⟨a,b⟩ := cross h.1 h.length []
  have c : At x x.1.pc (scan x.1.pos x.2) := ⟨h.2.1,rfl,rfl,h.2.2⟩
  simp only [List.append_nil,List.nil_append,full] at a b
  constructor
  · rw [c.fires]
    exact a
  · intro j l
    simpa [enter,alert,empty,target,full] using b j l

theorem quiet {x : Machine} {n : Nat} (h : ∀i,i<n → Clear (after x i)) :
    run (enter x) (time x n)=enter (after x n) ∧
    ∀j,j<time x n → report (run (enter x) j)=false := by
  induction n with
  | zero => exact ⟨rfl,fun _ l => by cases l⟩
  | succ n ih =>
    obtain ⟨s,a⟩ := ih (fun i l => h i (by omega))
    obtain ⟨u,v⟩ := h n (by omega)
    obtain ⟨g,t⟩ := contact u
    rw [time,run.add,s,g]
    refine ⟨rfl,?_⟩
    intro j l
    by_cases e : j<time x n
    · exact a j e
    rw [show j=time x n+(j-time x n) by omega,run.add,s]
    exact Bool.eq_false_iff.mpr (fun b => v ((t _ (by omega)).mp b).2)

theorem fire {x : Machine} {n : Nat} (h : ∀i,i<n → Clear (after x i))
    (a : Valid (after x n)) (b : target (after x n)) :
    ∀j,j<time x (n+1) → (report (run (enter x) j)=true ↔ j+1=time x (n+1)) := by
  obtain ⟨s,c⟩ := quiet h
  obtain ⟨_,t⟩ := contact a
  have g := a.length
  rw [time]
  intro j l
  by_cases e : j<time x n
  · rw [c j e]
    simp;omega
  rw [show j=time x n+(j-time x n) by omega,run.add,s,t _ (by omega)]
  exact ⟨fun ⟨u,_⟩ => by omega,fun _ => ⟨by omega,b⟩⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.MeterPort.Balance
