import Rule30.ForwardLoomBobbinTwinSlot

/-! Three independent kinds of raw data-controlled writes recur on each live Bobbin orbit. Source addresses, including every input bit's growing stride, are independent of the data. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Twin
open HiddenTile.Ivy.Fifo (Word line table takeOne tick)
set_option maxHeartbeats 1600000

/-- A genuine command opening and one bit of the ordinary CA, followed
by the exact new queue. The tail belongs to the same source at both dates. -/
def feeds (w : Word) (k : Nat) (b : Bool) (out : Word) :=
  ∃s≥k,∃tail,Logic.Visit w k s ∧ Return.sample w k s=b ∧
    line source w k=b::tail ∧
    line source w (k+1)=tail++(if Return.sample w k s then out else [])

theorem physical (a v : Word) (b : Bool) (m j : Nat) (l : j<3) :
    let u := a++b::v
    feeds (input u) (stepAt u.length m a.length j) b (appendAt j) := by
  dsimp only
  obtain ⟨⟨tail,h⟩,q⟩ := selected a v b m j l
  obtain ⟨s,w,z,r,e⟩ := Return.writtenBy h
  rw [q] at e
  exact ⟨s,w,tail,z,r,h,e⟩

theorem successor (n m : Nat) : size (m+1) n=size m n+5*n := by
  rw [sizeFive,sizeFive,show m+1+2=m+2+1 by omega,Nat.succ_mul (m+2) n,Nat.mul_add]

theorem growing (u : Word) (m : Nat) :
    (line source (input u) (date u.length (m+1))).length=
      (line source (input u) (date u.length m)).length+5*u.length := by
  rw [←schedule,←schedule,first,first,count (by rfl),count (by rfl),successor]

theorem apart (m n i : Nat) (l : i<n) : size m i+5*m+5≤size m n := by
  have w : size m (i+1)≤size m n := Nat.mul_le_mul_left _ l
  unfold size at *
  rw [Nat.mul_succ] at w
  unfold width at w
  unfold width
  omega

theorem advances (n m i : Nat) (l : i<n) :
    stepAt n m i 0<stepAt n m i 1 ∧ stepAt n m i 1<stepAt n m i 2 ∧
    stepAt n m i 2<stepAt n (m+1) i 0 := by
  have z := apart m n i l
  have e : offsetAt 0=1 := rfl
  have f : offsetAt 1=0 := rfl
  have g : offsetAt 2=3 := rfl
  simp only [stepAt,slot,e,f,g,date,successor]
  omega

theorem recurrent (a v : Word) (b : Bool) (m : Nat) :
    let u := a++b::v
    let w := input u
    let t := stepAt u.length m a.length
    let s := stepAt u.length (m+1) a.length 0
    (t 0<t 1 ∧ t 1<t 2 ∧ t 2<s) ∧
    feeds w (t 0) b P ∧ feeds w (t 1) b Z ∧ feeds w (t 2) b X ∧ feeds w s b P := by
  exact ⟨advances _ _ _ (by simp),physical _ _ _ _ 0 (by decide),physical _ _ _ _ 1 (by decide),
    physical _ _ _ _ 2 (by decide),physical _ _ _ _ 0 (by decide)⟩

theorem room (n m : Nat) (h : 0<n) : m≤date n m := by
  induction m with
  | zero => omega
  | succ m ih =>
    have w := apart m n 0 h
    rw [date]
    omega

/-- A single member of the family need not have any fixed storage bound.
Beyond each requested command, both possible data values still govern
all three kinds of writes, on the same program with matching cursors. -/
theorem independent (a v : Word) (u : Nat) :
    let n := a.length+v.length+1
    let k := stepAt n u a.length
    u≤k 0 ∧ ∀b : Bool,
      let w := input (a++b::v)
      feeds w (k 0) b P ∧ feeds w (k 1) b Z ∧ feeds w (k 2) b X := by
  refine ⟨?_,fun b => ?_⟩
  · dsimp only [stepAt,slot]
    have := room (a.length+v.length+1) u (by omega)
    omega
  have h := (recurrent a v b u).2
  rw [show (a++b::v).length=a.length+v.length+1 by simp;omega] at h
  exact ⟨h.1,h.2.1,h.2.2.1⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Twin
