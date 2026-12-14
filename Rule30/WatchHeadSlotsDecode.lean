import Rule30.WatchHeadSlotsMachine

/-!
A single bounded row window gives the phase, the entire occupancy
map, the remaining gap and both amounts. The observer can enlarge
the window by the ordinary light-cone speed. No earlier steps or
instruction count are arguments of the decoder.
-/
namespace Rule30.HeadSlots
open HeadBalances (seek)
open HeadEquity (flag marks last firstMark clock)
open Quad.Hidden (bank)
open HeadRates (shift)

def room (r n : Nat) (s : State) (k : Nat) :=
  r+372*(n+4)≤k ∧ 92*s.phase≤k+r

def phaseAt (x : Row) (k : Nat) :=
  (↑(clock x k)+33-seek x 1 (-k) (2*k)).toNat/92

def read (x : Row) (k : Nat) : State :=
  let t := phaseAt x k
  ⟨t+2^low t-1,low t⟩

def decode (x : Row) (k : Nat) :=
  let s := read x k
  let n := HeadEquity.origin x k
  (s.u n,s.v n,s.slots)

variable {x : Row} {r n k : Nat} {s : State}

private theorem forward {l : Int} (h : Center.Edge x l)
    (b : Int) (a : b≤l) (w : l≤b+k) : seek x 1 b k=l := by
  induction k generalizing b with
  | zero => rw [seek];omega
  | succ k ih =>
    rw [seek]
    by_cases e : b=l
    · rw [e,h.1,if_pos rfl]
    rw [h.2 _ (by omega),if_neg (by decide)]
    exact ih _ (by omega) (by omega)

private theorem backward {j : Int} (h : x j=true) (b : Int) (l : j≤b) (u : b≤j+k)
    (a : ∀ i,j<i → i≤b → x i=false) : seek x (-1) b k=j := by
  induction k generalizing b with
  | zero => rw [seek];omega
  | succ k ih =>
    rw [seek]
    by_cases e : b=j
    · rw [e,h,if_pos rfl]
    rw [a _ (by omega) (by omega),if_neg (by decide)]
    exact ih _ (by omega) (by omega) (fun i p q => a _ p (by omega))

theorem Engine.marks (h : Engine x r n s) (a : room r n s k) :
    clock x k=r ∧ HeadEquity.origin x k=n := by
  have d := a.1
  let y := bank (HeadEquity.marks n)
  have f : HeadEquity.High y n := fun _ _ => rfl
  have eq (i : Int) (hi : 33≤i) : flag x (i+↑r)=flag y i := by
    rw [flag,flag,show i+↑r+372=i+372+↑r by omega,h.high i hi,h.high _ (by omega)]
  have b : last x k=372*(↑n+3)+328+↑r := by
    refine backward ?_ _ (by omega) (by omega) ?_
    · rw [eq _ (by omega)]
      exact f.mark _ (Or.inr rfl)
    intro i hi _
    rw [←Int.sub_add_cancel i (r:Int),eq _ (by omega)]
    exact f.quiet _ (by omega) (by omega)
  have g : firstMark x k=328+↑r := by
    rw [firstMark,b]
    refine backward ?_ _ (by omega) (by omega) ?_
    · rw [eq _ (by omega),show (328:Int)=372*0+328 by decide]
      exact f.mark _ (Or.inl rfl)
    intro i hi hu
    rw [←Int.sub_add_cancel i (r:Int),eq _ (by omega)]
    exact f.quiet _ (by omega) (by omega)
  rw [clock,HeadEquity.origin,b,g]
  omega

theorem Engine.phaseAt (h : Engine x r n s) (a : room r n s k) :
    HeadSlots.phaseAt x k=s.phase := by
  have l := a.1
  have d := a.2
  rw [HeadSlots.phaseAt,(h.marks a).1,forward h.low _ (by unfold bottom;omega)
    (by unfold bottom;omega),bottom]
  omega

theorem Engine.parsed (h : Engine x r n s) (a : room r n s k) :
    read x k=s ∧ decode x k=(s.u n,s.v n,s.slots) := by
  have f : read x k=s := by
    rw [read,h.phaseAt a,h.valid.rank.1,h.valid.rank.2,Nat.add_sub_cancel]
  rw [decode,f,(h.marks a).2]
  exact ⟨rfl,rfl⟩

theorem Engine.digits (h : Engine x r n s) (w : Nat) :
    (train n).count (shift x r) w=s.phase%2^w := by
  rw [h.exactRow,HeadContact.Train.decode]

theorem Engine.space (h : Engine x r n s) (a : room r n s k) :
    room (r+s.ticks) n s.next (k+s.ticks) := by
  rw [room,h.valid.clock,State.ticks]
  unfold room at a
  omega

end Rule30.HeadSlots
