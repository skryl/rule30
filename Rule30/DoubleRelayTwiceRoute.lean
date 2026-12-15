import Rule30.DoubleRelayTwiceEdit

/-!
Two separate banks. The first tries to subtract two units. Each
successful unit authorizes one debit of the second bank. The second
bank can also hold the complemented representation of a growing
balance. Its two enables are calculated from the first terminal packet.
-/
namespace Rule30.Two.Feedback.Five.Twice
open Control Recurrent

def route (s : State) := flags (!first s) (!first s && !second s)
def due (a : Nat) := decide (0<a)
def again (a : Nat) := decide (1<a)
def paid (a : Nat) := min a 2

def result (a k : Nat) (q c : Bool) :=
  flags (borrow a q) (borrow (debit a k q) c)

def signals (a : Nat) := flags (decide (a=0)) (decide (a=1))
def failed (s : State) := first s || second s
def natural (v : Nat) (s : State) := if failed s then 0 else v

theorem settle (a k : Nat) (q c : Bool) :
    natural (debit (debit a k q) k c) (result a k q c)=a-q.toNat-c.toNat := by
  unfold natural failed result
  rw [first_flags,second_flags]
  by_cases r : borrow a q=true
  · have t := r
    rw [borrow,Bool.and_eq_true] at t
    have h : a=0 := of_decide_eq_true t.2
    rw [r,Bool.true_or,if_pos rfl,h];omega
  have b := Bool.eq_false_iff.mpr r
  have z : debit a k q=a-q.toNat := by simp [debit,b]
  rw [b,z,Bool.false_or]
  by_cases e : borrow (a-q.toNat) c=true
  · have t := e
    rw [borrow,Bool.and_eq_true] at t
    have h : a-q.toNat=0 := of_decide_eq_true t.2
    rw [if_pos e,h];omega
  simp [debit,Bool.eq_false_iff.mpr e]

theorem classify (a : Nat) {k : Nat} (pos : 0<k) :
    result a k true true=signals a := by
  have w : 1<2^k := by
    cases k with
    | zero => omega
    | succ k => rw [Nat.pow_succ];have := Nat.pow_pos (n:=k) (by decide : 0<2);omega
  have g : debit a k true=0 ↔ a=1 := by
    by_cases h : a=0 <;> simp [debit,borrow,h] <;> omega
  simp [result,signals,borrow,g]

theorem routing (a : Nat) : route (signals a)=flags (due a) (again a) := by
  unfold route signals
  rw [first_flags,second_flags]
  congr 1 <;> apply Bool.eq_iff_iff.mpr <;> simp [due,again] <;> omega

theorem debt (a : Nat) : (due a).toNat+(again a).toNat=paid a := by
  by_cases h : 0<a <;> by_cases u : 1<a <;> simp [due,again,paid,h,u] <;> omega

theorem shortage (a b l : Nat) :
    failed (result b l (due a) (again a))=true ↔ b<paid a := by
  unfold failed result
  rw [first_flags,second_flags]
  by_cases h : b=0
  · simp [h,borrow,due,again,paid];omega
  have t : borrow b (due a)=false := by simp [borrow,h]
  have z : debit b l (due a)=b-(due a).toNat := by simp [debit,t]
  rw [t,z]
  by_cases g : 0<a <;> simp [borrow,due,again,paid,g] <;> omega

def arm (b l : Nat) (y : Row) :=
  Dense.load (Device.map route).tape (Dense.load (tape b l) y)
def select (x : Row) := frame x 10
def startY (x : Row) (k : Nat) := select (visit x k)
def turns (k l : Nat) := 12*k+10+12*l

variable {a b k l : Nat} {x y : Row}

theorem enabled {s : State} {u v : Bool} (h : Held x (arm b l y) s)
    (g : route s=flags u v) : Bank (select x) b l y u v := by
  have r := (Device.map route).run h
  have t : (Device.map route).tape.length=10 := Device.cost_map _
  rw [t,Device.apply_map,g] at r;exact r

theorem entered (v : Bank x a k (arm b l y) true true) (small : a<2^k) (pos : 0<k) :
    Held (visit x k) (arm b l y) (signals a) ∧ Bank (startY x k) b l y (due a) (again a) := by
  have r : Held (visit x k) (arm b l y) (result a k true true) := (v.twice small).2.2.2
  rw [classify a pos] at r
  exact ⟨r,enabled r (routing a)⟩

theorem finish (x : Row) (k l : Nat) :
    visit (startY x k) l=frame x (turns k l) := by
  rw [visit,startY,select,visit,turns,frame_add,frame_add]

structure Trace (x : Row) (a k b l : Nat) (y : Row) : Prop where
  openingX : sample read x k=a
  middleX : sample middle x k=debit a k true
  finalX : natural (sample closed x k) (signals a)=a-2
  packetX : Held (visit x k) (arm b l y) (signals a)
  controls : Bank (startY x k) b l y (due a) (again a)
  openingY : sample read (startY x k) l=b
  middleY : sample middle (startY x k) l=debit b l (due a)
  finalY : natural (sample closed (startY x k) l) (result b l (due a) (again a))=b-paid a
  packetY : Held (frame x (turns k l)) y (result b l (due a) (again a))

theorem process (v : Bank x a k (arm b l y) true true) (small : a<2^k) (pos : 0<k)
    (fits : b<2^l) : Trace x a k b l y := by
  obtain ⟨r,t⟩ := entered v small pos
  obtain ⟨o,m,f,_⟩ := v.twice small
  obtain ⟨s,g,u,h⟩ := t.twice fits
  rw [finish] at h
  refine ⟨o,m,?_,r,t,s,g,?_,h⟩
  · rw [f,←classify a pos,settle];rfl
  rw [u,settle,Nat.sub_sub,debt]

/-- Complemented Y receives exactly the number of successful source
debits if it has enough space. All of its digits are measured again. -/
theorem Trace.credit (r : Trace x a k b l y) (room : paid a≤b) (fits : b<2^l) :
    (2^l-1)-sample closed (startY x k) l=(2^l-1-b)+paid a := by
  have e := r.finalY
  rw [natural,if_neg (fun h => Nat.not_lt_of_ge room ((shortage a b l).mp h))] at e
  omega

end Rule30.Two.Feedback.Five.Twice
