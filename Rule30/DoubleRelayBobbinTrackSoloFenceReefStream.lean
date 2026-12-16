import Rule30.DoubleRelayBobbinTrackSoloFenceReefChain

/-! Independent pairs on an arbitrary stream, with a common periodic western half-line. The first nonzero generated voltage selects the first unclocked 00 on the literal column. An all-inactive stream remains silent forever. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Stream
abbrev Data := Nat → Bool × Bool

def site (j : Nat) : Int := 17+15*↑j
def address (i : Int) : Nat := ((i-17)/15).toNat
def row (p : Data) : Row := fun i =>
  if i=site (address i) then (p (address i)).1
  else if i=site (address i)+1 then (p (address i)).2 else stock i

def mark (p : Data) (j : Nat) := (p j).1 || !(p j).2
def time (j : Nat) := 30*(j+1)+5

theorem index (j : Nat) : site j=endSite (j+1) := by
  unfold site endSite
  omega

theorem ordinary (p : Data) (j : Nat) :
    row p (site j)=(p j).1 ∧ row p (site j+1)=(p j).2 ∧ row p (site j+2)=true := by
  have a (k : Int) (l : 0≤k) (u : k<15) : address (site j+k)=j := by
    unfold address site
    omega
  have q : stock (site j+2)=true := (cycle (j:=4) (by unfold site;omega)).trans (by decide)
  rw [row,row,row,show address (site j)=j by simpa using a 0 (by decide) (by decide),
    a _ (by decide) (by decide),a _ (by decide) (by decide)]
  simp [q,show site j+2≠site j by omega,show site j+2≠site j+1 by omega,
    show site j+1≠site j by omega]

theorem gates (p : Data) (j : Nat) : result (row p) (site j)=mark p j := by
  obtain ⟨a,b,c⟩ := ordinary p j
  rw [result,a,b,c,mark]
  cases (p j).1 <;> cases (p j).2 <;> decide

/-- Four simultaneous ticks on every input pair, including
the pairs beyond the first active one. -/
theorem together (p : Data) (j : Nat) : run (row p) 4 (site j)=mark p j := by
  let x : Row := fun i => if i<site j then stock i else row p i
  have h : Base x (site j) := by
    intro i l
    rw [show x i=stock i from if_pos l]
    exact cycle (by unfold site;omega)
  have m : run (row p) 4 (site j)=run x 4 (site j) := by
    apply light_cone
    intro i l _
    unfold x
    split
    · rw [row,if_neg (by unfold site at *;omega),if_neg (by unfold site at *;omega)]
    rfl
  rw [m,h.output,←gates]
  simp [result,x,show ¬site j+1<site j by omega,show ¬site j+2<site j by omega]

theorem control (p : Data) (j : Nat) (h : ∀k<j,mark p k=false) :
    Base (row p) (site j) := by
  intro i l
  have q (k : Nat) (a : k<j) : (p k).1=false ∧ (p k).2=true := by
    simpa [mark] using h k a
  have e : row p i=stock i := by
    rw [row]
    split
    · rename_i g
      rw [(q _ (by unfold site at *;omega)).1,cycle (i:=i) (j:=2) (by unfold site at g;omega)]
      decide
    split
    · rename_i g
      rw [(q _ (by unfold site at *;omega)).2,cycle (i:=i) (j:=3) (by unfold site at g;omega)]
      decide
    rfl
  exact e.trans (cycle (by unfold site;omega))

theorem inspect (p : Data) (j : Nat) (h : ∀k<j,mark p k=false) :
    Decision (row p) (time j) (mark p j) := by
  have e := control p j h
  rw [index] at e
  rw [←gates,index]
  exact e.decision (by omega)

theorem report (p : Data) (j : Nat) (h : ∀k<j,mark p k=false) (a : mark p j=true) :
    First (row p) (time j) := ⟨(inspect p j h).2.mpr a,(inspect p j h).1⟩

theorem silent (p : Data) (h : ∀j,mark p j=false) (t : Nat) : ¬bell (row p) t :=
  (inspect p t (fun k _ => h k)).1 t (by unfold time;omega)

theorem before (p : Data) (j : Nat) (a : mark p j=true) :
    ∃t≤time j,bell (row p) t := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : ∀k<j,mark p k=false
    · exact ⟨_,Nat.le_refl _,(report p j h a).1⟩
    simp only [Classical.not_forall,Bool.not_eq_false] at h
    obtain ⟨k,l,e⟩ := h
    obtain ⟨t,b,c⟩ := ih k l e
    exact ⟨t,by unfold time at *;omega,c⟩

theorem exact (p : Data) :
    (∃t,bell (row p) t) ↔ ∃j,run (row p) 4 (site j)=true := by
  constructor
  · rintro ⟨t,u⟩
    apply Classical.byContradiction
    intro h
    exact silent p (fun j => by
      cases a : mark p j
      · rfl
      exact False.elim (h ⟨j,(together p j).trans a⟩)) t u
  rintro ⟨j,u⟩
  obtain ⟨t,_,v⟩ := before p j ((together p j).symm.trans u)
  exact ⟨t,v⟩

end Stream

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
