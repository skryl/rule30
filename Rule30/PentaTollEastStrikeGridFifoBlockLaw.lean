import Rule30.PentaTollEastStrikeGridFifoBlockPath

/-! Each generated pair writes a whole prescribed block followed by
the current value of a live pickup. One head leaves per subsequent
command. Only the trailing singleton can restore the pair. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Block
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 650

def span (w : List Bool) := w.length+2
def start (p w : List Bool) (j : Nat) := p.length+span w*j
def index (p w : List Bool) (k : Nat) := (k-p.length)/span w
def offset (p w : List Bool) (k : Nat) := (k-p.length)%span w
def read (p w : List Bool) (g : Gate) (x : Row) (j : Nat) :=
  Admission.apply g (pickup x (start p w j))
def live (p w : List Bool) (g : Gate) (x : Row) : Nat → Bool
  | 0 => p.any id
  | j+1 => live p w g x j && read p w g x j
def held (p w : List Bool) (g : Gate) (x : Row) (j : Nat) : Bit :=
  select g (live p w g x j) (pickup x (start p w j))
def payload (s : List Bool) : Bit → List Bool
  | none => []
  | some b => s++[b]
def body (p w : List Bool) (g : Gate) (x : Row) (j : Nat) : Nat → List Bool
  | 0 => Append.full (live p w g x j)
  | i+1 => payload (w.drop i) (held p w g x j)
def frame (p w : List Bool) (g : Gate) (x : Row) (j : Nat) : Nat → Quint.Label
  | 0 => Closed.packet (Write.pair (live p w g x j))
  | i+1 => packet w[i]? (held p w g x j)
def queue (p w : List Bool) (g : Gate) (x : Row) (k : Nat) :=
  if k<p.length then Append.queue p k else body p w g x (index p w k) (offset p w k)
def state (p w : List Bool) (g : Gate) (x : Row) (k : Nat) :=
  if k<p.length then Append.state p k else frame p w g x (index p w k) (offset p w k)
def event (p w : List Bool) (g : Gate) (x : Row) (k : Nat) :=
  if k<p.length then false else !live p w g x (index p w k)

variable {p w : List Bool} {g : Gate} {x : Row} {k i j : Nat}

theorem forward (p w : List Bool) (j : Nat) :
    start p w (j+1)=start p w j+span w := by
  rw [start,start,Nat.mul_succ,←Nat.add_assoc]

theorem divide (p : List Bool) (j : Nat) (h : i<span w) :
    index p w (start p w j+i)=j ∧ offset p w (start p w j+i)=i := by
  have d : start p w j+i-p.length=i+span w*j := by unfold start;omega
  rw [index,offset,d,Nat.add_mul_div_left _ _ (by unfold span;omega),
    Nat.div_eq_of_lt h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem decompose (w : List Bool) (l : p.length≤k) :
    ∃j i,k=start p w j+i ∧ i<span w := by
  refine ⟨index p w k,offset p w k,?_,Nat.mod_lt _ (by unfold span;omega)⟩
  rw [start,index,offset,Nat.add_assoc,Nat.add_comm (span w*_),Nat.mod_add_div]
  omega

theorem current (p : List Bool) (g : Gate) (x : Row) (j : Nat) (l : i<span w) :
    state p w g x (start p w j+i)=frame p w g x j i ∧
    queue p w g x (start p w j+i)=body p w g x j i ∧
    event p w g x (start p w j+i)=(!live p w g x j) := by
  have d : ¬start p w j+i<p.length := by unfold start;omega
  obtain ⟨a,b⟩ := divide p j l
  rw [state,queue,event,if_neg d,if_neg d,if_neg d,a,b]
  exact ⟨rfl,rfl,rfl⟩

theorem initial (p w : List Bool) (g : Gate) (x : Row) (j : Nat) :
    state p w g x (start p w j)=Closed.packet (Write.pair (live p w g x j)) ∧
    queue p w g x (start p w j)=Append.full (live p w g x j) ∧
    event p w g x (start p w j)=(!live p w g x j) :=
  current p g x j (show 0<span w by unfold span;omega)

theorem before (w : List Bool) (g : Gate) (x : Row) (l : k≤p.length) :
    state p w g x k=Append.state p k ∧ queue p w g x k=Append.queue p k := by
  by_cases d : k<p.length
  · simp only [state,queue,if_pos d,and_self]
  have a := initial p w g x 0
  rw [show start p w 0=k by unfold start;rw [Nat.mul_zero];omega,live] at a
  rw [a.1,a.2.1,Append.state,dif_neg d,Append.complete (by omega),Append.remaining (by omega),
    Nat.sub_eq_zero_of_le l,Write.first,Append.start]
  exact ⟨rfl,rfl⟩

theorem valid (p w : List Bool) (g : Gate) (x : Row) (j : Nat) :
    (held p w g x j).isNone=(!live p w g x j) ∧
    (held p w g x j).getD false=live p w g x (j+1) := by
  rw [held,select,live,read]
  cases live p w g x j <;> exact ⟨rfl,rfl⟩

theorem append (p w : List Bool) (g : Gate) (x : Row) (j : Nat) :
    queue p w g x (start p w j+1)=
      if queue p w g x (start p w j)=[true,true] then w++[read p w g x j] else [] := by
  rw [(current p g x j (show 1<span w by unfold span;omega)).2.1,
    (initial _ _ _ _ _).2.1,body,held,select,read]
  cases live p w g x j <;> rfl

theorem pending (p : List Bool) (g : Gate) (x : Row) (j : Nat)
    (a : live p w g x j=true) (l : i≤w.length) :
    queue p w g x (start p w j+i+1)=w.drop i++[read p w g x j] := by
  rw [Nat.add_assoc,(current p g x j (show i+1<span w by unfold span;omega)).2.1,
    body,held,select,a]
  rfl

theorem pop (p : List Bool) (g : Gate) (x : Row) (j : Nat) (l : i<w.length) :
    queue p w g x (start p w j+i+1+1)=(queue p w g x (start p w j+i+1)).tail := by
  have a := (current p g x j (show i+1<span w by unfold span;omega)).2.1
  have b := (current p g x j (show i+1+1<span w by unfold span;omega)).2.1
  rw [show start p w j+i+1+1=start p w j+(i+1+1) by omega,
    show start p w j+i+1=start p w j+(i+1) by omega,a,b,body,body,List.drop_eq_getElem_cons l]
  rcases held p w g x j with _|v <;> rfl

theorem restart (p w : List Bool) (g : Gate) (x : Row) (j : Nat) :
    queue p w g x (start p w j+w.length+1+1)=
      if queue p w g x (start p w j+w.length+1)=[true] then [true,true] else [] := by
  rw [show start p w j+w.length+1+1=start p w (j+1) by rw [forward];unfold span;omega,
    (initial _ _ _ _ _).2.1,Nat.add_assoc,
    (current p g x j (show w.length+1<span w by unfold span;omega)).2.1,
    body,List.drop_length,←(valid _ _ _ _ _).2]
  rcases held p w g x j with _|(_|_) <;> rfl

theorem empty (p w : List Bool) (g : Gate) (x : Row) (k : Nat) :
    event p w g x k=true ↔ queue p w g x k=[] := by
  by_cases l : k<p.length
  · rw [event,queue,if_pos l,if_pos l,Append.before l]
    simp
  obtain ⟨j,i,rfl,h⟩ := decompose w (show p.length≤k by omega)
  have a := current p g x j h
  rw [a.2.2,a.2.1]
  cases i with
  | zero => rw [body];cases live p w g x j <;> simp [Append.full]
  | succ i =>
    rw [body,←(valid _ _ _ _ _).1]
    rcases held p w g x j with _|b <;> simp [payload]

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Block
