import Rule30.CompassGrowthCounterRedirect

/-!
The zero start enumerates every pair of naturals at both DECJZ
instructions, and at both ordinary INC instructions. All visits
are on a single trajectory.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Track
open Two (Config)

variable (q : Track)

def Leads (p v : Slot) := ∃ k, iterateSource q.next p k=v

theorem combine (p : Slot) (k l : Nat) :
    iterateSource q.next p (k+l)=iterateSource q.next (iterateSource q.next p k) l := by
  induction k generalizing p with
  | zero => simp [iterateSource]
  | succ k ih => simp only [Nat.succ_add,iterateSource,ih]

theorem Leads.trans {q : Track} {p v w : Slot} (a : q.Leads p v) (b : q.Leads v w) :
    q.Leads p w := by
  obtain ⟨i,e⟩ := a
  obtain ⟨k,f⟩ := b
  exact ⟨i+k,by rw [combine,e,f]⟩

theorem slide (j : Nat) (o : Bool) (s k : Nat) (h : s+k≤q.finish j) :
    iterateSource q.next (.move j o s) k=.move j o (s+k) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [iterateSource,next,if_neg (by omega),ih _ (by omega),show s+1+k=s+(k+1) by omega]

theorem during {j s : Nat} {o : Bool} (h : q.Valid (.move j o s)) :
    q.Leads (q.entry j o) (.move j o s) := by
  have a : q.start j+(s-q.start j)=s := Nat.add_sub_of_le h.1
  exact ⟨s-q.start j,by rw [entry,slide _ _ _ _ _ (by rw [a];exact h.2),a]⟩

theorem cross (j : Nat) (o : Bool) : q.Leads (q.entry j o) (q.next (q.last j o)) :=
  (q.during (q.final j o)).trans ⟨1,rfl⟩

theorem round (j : Nat) :
    q.Leads (q.entry j true) (q.entry j false) ∧
    q.Leads (q.entry j false) (.grow j) ∧
    q.Leads (.grow j) (q.entry (j+1) true) := by
  have a := q.cross j true
  have b := q.cross j false
  simp [last,next] at a b
  exact ⟨a,b,1,rfl⟩

theorem levels (j : Nat) : q.Leads (q.entry 0 true) (q.entry j true) := by
  induction j with
  | zero => exact ⟨0,rfl⟩
  | succ j ih =>
    obtain ⟨a,b,c⟩ := q.round j
    exact ((ih.trans a).trans b).trans c

theorem visit {p : Slot} (h : q.Valid p) (u : ∀ s, p≠.boot s) :
    q.Leads (q.entry 0 true) p := by
  cases p with
  | move j o s =>
    apply Leads.trans _ (q.during h)
    cases o
    · exact (q.levels j).trans (q.round j).1
    exact q.levels j
  | grow j =>
    have a := q.round j
    exact ((q.levels j).trans a.1).trans a.2.1
  | boot s => exact False.elim (u s rfl)

def occurrence (c : Config PC) : Slot :=
  let j := c.x+c.y
  match c.pc with
  | .testX => .move j true (q.start j+2*c.y)
  | .testY => .move j false (q.start j+2*c.x)
  | .putY => .move (j+1) true (q.start (j+1)+2*c.y+1)
  | .putX => .move (j+1) false (q.start (j+1)+2*c.x+1)
  | .grow => .grow c.x

theorem enumerates (z : q.n=0) (c : Config PC) (a : c.pc=.grow → c.y=0) :
    let p := q.occurrence c
    q.Valid p ∧ q.report p=c ∧ q.Leads (q.entry 0 true) p := by
  have f : q.Valid (q.occurrence c) ∧ q.report (q.occurrence c)=c := by
    rcases c with ⟨pc,x,y⟩
    have h := q.size (x+y)
    have k := q.size (x+y+1)
    cases pc <;> simp [occurrence,Valid,report,z,Nat.add_sub_cancel_left] at h k a ⊢ <;> omega
  refine ⟨f.1,f.2,q.visit f.1 ?_⟩
  intro s
  cases b : c.pc <;> simp [occurrence,b]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Track
