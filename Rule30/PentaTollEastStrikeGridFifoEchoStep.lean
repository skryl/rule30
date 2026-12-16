import Rule30.PentaTollEastStrikeGridFifoEchoWalk

/-! A slower scan with exactly one designated pause per active epoch.
Each candidate pin time is selected in infinitely many epochs. Moving
west by one lets the observer approach the test without pausing at any
unwanted time. The two expressions for the address use only the tick. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Echo.Step
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 680

def goal (j : Nat) := 3670016*offset j+3215284

def amount (j u : Nat) :=
  let p := goal j
  if p+17<j then
    if u≤p then min (2*u) p else 2*p+2-u
  else 0

def lag (t : Nat) := amount t.log2 (offset t)
def shift (t : Nat) : Int := (t:Int)-lag t
def center (t : Nat) := shift t-8
def paused (t : Nat) := goal t.log2+17<t.log2 ∧ offset t=goal t.log2

variable {j t u p : Nat}

theorem even (j : Nat) : goal j%2=0 := by unfold goal;omega

theorem limit (j u : Nat) : amount j u≤j := by
  unfold amount
  dsimp only
  split
  · split <;> omega
  omega

theorem close (t : Nat) : t-(t.log2:Int)-8≤center t ∧ center t≤(t:Int)-8 := by
  have := limit t.log2 (offset t)
  unfold center shift lag
  omega

theorem reset (j : Nat) : amount j 0=0 ∧ amount j (2^j)=0 := by
  have := Walk.room j
  unfold amount
  dsimp only
  constructor <;> repeat' first | omega | split

theorem tomorrow (t : Nat) : lag (t+1)=amount t.log2 (offset t+1) := by
  by_cases a : t=0
  · rw [a,Nat.zero_add,lag,show (1:Nat).log2=0 by exact Walk.epoch (by decide) (by decide),
      Nat.log2_zero]
    unfold amount
    dsimp only
    split <;> omega
  have u := Walk.window a
  by_cases b : t+1<2*lead t
  · have r := Walk.epoch (j:=t.log2) (t:=t+1) (Nat.le.step u.1) b
    have s : offset (t+1)=offset t+1 := by
      rw [offset,offset,lead,lead,r]
      unfold lead at u
      omega
    rw [lag,r,s]
  have e : 2^(t.log2+1)=t+1 := by
    unfold lead at b u
    rw [Nat.pow_succ]
    omega
  have r := Walk.epoch (j:=t.log2+1) (t:=t+1) (by omega) (by omega)
  have s : offset (t+1)=0 := by rw [offset,lead,r,e,Nat.sub_self]
  have m : offset t+1=2^t.log2 := by unfold offset lead;unfold lead at u b;omega
  rw [lag,s,m,(reset _).1,(reset _).2]

theorem hold (h : paused t) :
    shift t=↑(lead t) ∧ center (t+1)=center t ∧ t=2^t.log2+goal t.log2 := by
  obtain ⟨l,e⟩ := h
  have a : t≠0 := by intro d;rw [d,Nat.log2_zero] at l;omega
  have := (Walk.window a).1
  have b : t=2^t.log2+goal t.log2 := by
    unfold offset lead at e
    unfold lead at this
    omega
  refine ⟨?_,?_,b⟩
  · rw [shift,lag,e,amount]
    rw [if_pos l,if_pos (Nat.le_refl _)]
    unfold lead
    omega
  rw [center,center,shift,shift,tomorrow,lag,e,amount,amount]
  rw [if_pos l,if_pos l,if_neg (by omega),if_pos (Nat.le_refl _)]
  omega

theorem directions (e : ¬paused t) :
    center (t+1)=center t-1 ∨ center (t+1)=center t+1 ∨ center (t+1)=center t+2 := by
  have a := even t.log2
  unfold paused at e
  rw [center,center,shift,shift,tomorrow,lag,amount,amount]
  split
  · split <;> split <;> omega
  omega

theorem speed (t : Nat) : center t-1≤center (t+1) ∧ center (t+1)≤center t+2 := by
  by_cases e : paused t
  · rw [(hold e).2.1];omega
  have := directions e
  omega

theorem schedule (l : goal j+17<j) :
    paused (2^j+goal j) ∧ center (2^j+goal j)=↑(2^j:Nat)-8 := by
  obtain ⟨a,b,c⟩ := position (p:=goal j) (j:=j) (by omega)
  have x : paused (2^j+goal j) := by rw [paused,a,c];exact ⟨l,rfl⟩
  exact ⟨x,by rw [center,(hold x).1,b]⟩

theorem visits (l : p%3670016=3215284) (cut : Nat) :
    ∃j,goal j=p ∧ p+17<j ∧ cut≤2^j+p := by
  let k := p/3670016
  let m := (p+cut.log2+18).log2+1
  let j := 2^m+k
  have u : p+cut.log2+18<2^m := by
    have d := (Walk.window (t:=p+cut.log2+18) (by omega)).2
    rw [show m=(p+cut.log2+18).log2+1 by rfl,Nat.pow_succ,Nat.mul_comm]
    exact d
  have g : k<2^m := by unfold k;omega
  have a : j.log2=m := Walk.epoch (by unfold j;omega) (by unfold j;omega)
  have r : offset j=k := by rw [offset,lead,a];exact Nat.add_sub_cancel_left _ _
  refine ⟨j,?_,?_,?_⟩
  · rw [goal,r]
    unfold k
    omega
  · unfold j
    omega
  by_cases c : cut=0
  · rw [c];exact Nat.zero_le _
  have z := (Nat.log2_lt c).mp (show cut.log2<j by unfold j;omega)
  omega

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Echo.Step
