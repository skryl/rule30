import Rule30.PentaTollEastStrikeGridFifoAppendPath

/-! A FIFO with one control bit. Remove the front. The first one
appends two ones immediately. Once the flag is set, only a singleton
one may append the pair. The rule is independent of the starting
length, the original word and the number of completed operations. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Append
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 650

def pop (q : Bool) (w : List Bool) : Bool × List Bool :=
  let head := w.headD false
  (q || head,w.tail ++ if head && (!q || w.tail.isEmpty) then [true,true] else [])

def seen (p : List Bool) (k : Nat) := (p.take k).any id
def full (q : Bool) := if q then [true,true] else []
def post (q : Bool) (d : Nat) := Closed.held q (d+1)
def queue (p : List Bool) (k : Nat) :=
  p.drop k ++ contents (post (seen p k) (k-p.length))
def state (p : List Bool) (k : Nat) : Quint.Label :=
  if l : k<p.length then Stem.packet p[k] (seen p k)
  else Closed.packet (post (seen p k) (k-p.length))
def report (p : List Bool) (k : Nat) := decide (p.any id=false ∧ p.length≤k)

variable {p : List Bool} {k : Nat}

theorem start (q : Bool) : contents (post q 0)=full q := by cases q <;> rfl

theorem headAfter (q : Bool) (d : Nat) : (contents (post q d)).headD false=q := by
  cases q
  · rw [post,Closed.stopped]
    rfl
  rw [post]
  by_cases h : (d+1)%2=0
  · rw [show d+1=2*((d+1)/2) by omega,(Closed.alive _).1]
    rfl
  rw [show d+1=2*(d/2)+1 by omega,(Closed.alive _).2]
  rfl

theorem update (l : k<p.length) : seen p (k+1)=(seen p k || p[k]) := by
  rw [seen,List.take_succ_eq_append_getElem l,List.any_append]
  simp [seen]

theorem complete (l : p.length≤k) : seen p k=p.any id := by
  rw [seen,List.take_of_length_le l]

theorem carrying (l : k≤p.length) : queue p k=p.drop k++full (seen p k) := by
  rw [queue,Nat.sub_eq_zero_of_le l,start]

theorem initial (p : List Bool) : (seen p 0,queue p 0)=(false,p) := by
  simp [carrying (Nat.zero_le p.length),seen,full]

theorem before (l : k<p.length) :
    queue p k=p[k]::(p.drop (k+1)++full (seen p k)) := by
  rw [carrying (Nat.le_of_lt l),List.drop_eq_getElem_cons l]
  rfl

theorem remaining (l : p.length≤k) :
    queue p k=contents (post (p.any id) (k-p.length)) := by
  rw [queue,List.drop_eq_nil_of_le l,List.nil_append,complete l]

theorem preliminaryStep (a q : Bool) (v : List Bool) :
    pop q (a::(v++full q))=(q || a,v++full (q || a)) := by
  cases a <;> cases q <;> simp [pop,full]

theorem terminalStep (q : Bool) (d : Nat) :
    pop q (contents (post q d))=(q,contents (post q (d+1))) := by
  cases q
  · rw [post,post,Closed.stopped,Closed.stopped]
    rfl
  have f : ∀i,pop true (contents i)=(true,Fifo.step (contents i) false) := by decide +kernel
  rw [f,post,post,Closed.law true (d+1)]

theorem law (p : List Bool) (k : Nat) :
    (seen p (k+1),queue p (k+1))=pop (seen p k) (queue p k) := by
  by_cases l : k<p.length
  · rw [before l,preliminaryStep,carrying (by omega),update l]
  rw [remaining (by omega),remaining (by omega),complete (by omega),complete (by omega),
    show k+1-p.length=k-p.length+1 by omega,terminalStep]

theorem empty (p : List Bool) (k : Nat) : report p k=true ↔ queue p k=[] := by
  by_cases l : k<p.length
  · rw [before l,report]
    simp [show ¬p.length≤k by omega]
  rw [remaining (by omega),←(Drain.layout _ false).2.2,post,Reference.state,report,decide_eq_true_eq]
  simp [show p.length≤k by omega]

theorem head (p : List Bool) (k : Nat) :
    (Two.Feedback.Five.packet (state p k)).testBit 7=(queue p k).headD false := by
  by_cases l : k<p.length
  · rw [state,dif_pos l,before l,(Stem.observe _ _).1]
    rfl
  rw [state,dif_neg l,complete (by omega),remaining (by omega)]
  exact (Closed.observe _).1

theorem next (l : k<p.length) :
    state p (k+1)=following p[k+1]? (seen p k || p[k]) := by
  by_cases d : k+1<p.length
  · rw [state,dif_pos d,List.getElem?_eq_getElem d,update l]
    rfl
  rw [state,dif_neg d,List.getElem?_eq_none (by omega),
    show k+1-p.length=0 by omega,update l]
  rfl

/-- The generated pair is still behind every unread symbol. -/
theorem appended (l : k<p.length) (h : p[k]=true) (j : Nat) (a : k<j) (e : j≤p.length) :
    seen p j=true ∧ queue p j=p.drop j++[true,true] := by
  have f : seen p j=true := by
    rw [seen,List.any_eq_true]
    refine ⟨true,List.mem_iff_getElem.mpr ⟨k,by rw [List.length_take];omega,?_⟩,rfl⟩
    rwa [List.getElem_take]
  exact ⟨f,by rw [carrying e,f];rfl⟩

theorem feedback (h : p.any id=true) (n : Nat) :
    queue p (p.length+2*n)=[true,true] ∧ queue p (p.length+2*n+1)=[true] := by
  rw [remaining (by omega),remaining (by omega),h,post,post,
    show p.length+2*n-p.length=2*n by omega,
    show p.length+2*n+1-p.length+1=2*(n+1) by omega,(Closed.alive _).2,(Closed.alive _).1]
  exact ⟨rfl,rfl⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Append
