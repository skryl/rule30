import Rule30.DrumEastLampFilterProgram

/-! The event predicate is a single fixed local function for all
transition tables, all inputs and all time-varying state filters. -/
namespace Rule30.DrumEast.Lamp.Branch.Filter
open Stream.Reader (view)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

def test (z : Row) :=
  (Mealy.stamp z && oneOrTwo (z 46) (z 86) (z 76)) ||
    (Branch.observes z && three (z 76) (z 81)) || observes z

def event (p : Program) (i : Nat) (q : Pair) :=
  (Mealy.visible p i ∧ oneOrTwo (xor (p i).2 (Stream.sign (prior p i))) q.1 q.2=true) ∨
    ((p i).1=6 ∧ three q.2 (xor q.1 q.2)=true) ∨ (p i).1=9

theorem xorPicture (p : Program) (a b : Bool) (tail : Row) (i : Nat)
    (h : (p i).1=6) :
    let z := view (row p a b tail) (7247+8580*i)
    let q := state p a b i
    z 76=q.2 ∧ z 81=xor q.1 q.2 := by
  have e := (Branch.picture p a b tail i h).2
  rw [state,h,step,write,if_pos (by decide)] at e
  exact ⟨e.1,e.2.trans ((show ∀a b, Gate.result (gate 6) a b=xor a b by decide) _ _)⟩

theorem testIff (p : Program) (a b : Bool) (tail : Row) (t : Nat) :
    test (view (row p a b tail) t)=true ↔
      ∃i,t=7247+8580*i ∧ event p i (state p a b i) := by
  simp only [test,Bool.or_eq_true,Bool.and_eq_true,Mealy.classified,Branch.classified,classified]
  constructor
  · rintro ((⟨⟨i,rfl,h⟩,u⟩|⟨⟨i,rfl,h⟩,u⟩)|⟨i,rfl,h⟩)
    · obtain ⟨_,d,_,x,y⟩ := Mealy.picture p a b tail i h
      rw [d,x,y] at u
      exact ⟨i,rfl,Or.inl ⟨h,u⟩⟩
    · obtain ⟨x,y⟩ := xorPicture p a b tail i h
      rw [x,y] at u
      exact ⟨i,rfl,Or.inr (Or.inl ⟨h,u⟩)⟩
    exact ⟨i,rfl,Or.inr (Or.inr h)⟩
  rintro ⟨i,rfl,⟨h,u⟩|⟨h,u⟩|h⟩
  · obtain ⟨_,d,_,x,y⟩ := Mealy.picture p a b tail i h
    exact Or.inl (Or.inl ⟨⟨i,rfl,h⟩,by rw [d,x,y];exact u⟩)
  · obtain ⟨x,y⟩ := xorPicture p a b tail i h
    exact Or.inl (Or.inr ⟨⟨i,rfl,h⟩,by rw [x,y];exact u⟩)
  exact Or.inr ⟨i,rfl,h⟩

def tick (j : Nat) := 101627+94380*j

variable (ms : Masks) (fs : Tables) (s : Nat → Bool) (a b : Bool) (tail : Row) (j : Nat)

theorem eventAt (q : Pair) :
    event (program ms fs s) (index j) q ↔ active (header (ms j)) q=true := by
  rw [event,program,Mealy.calibratedShow,Mealy.calibratedGate,xnor,entry]
  have d : index j%11=0 := by unfold index;omega
  rcases headers (ms j) with h|h|h|h
  · simp [h,active]
  · have c := Mealy.displayed (p:=silenced (plan ms fs s)) (j+1) (header (ms j)).2
      (by change silenced (plan ms fs s) (index j)=_
          rw [entry];exact Prod.ext h rfl)
    rw [show 11*(j+1)=index j by rfl] at c
    simp [h,d,c,active]
  · simp [h,active]
  simp [h,active]

theorem reads :
    let q := runState fs s a b j
    event (program ms fs s) (index j) (state (program ms fs s) a b (index j)) ↔
      Gate.result (ms j) q.1 q.2=true := by
  dsimp only
  rw [trajectory,eventAt]
  exact iff_of_eq (congrArg (fun x => x=true)
    (selected (ms j) (runState fs s a b j).1 (runState fs s a b j).2))

/-- The detector takes only the current local view. It does not read
the tables, the selected set, or the current tick as an argument. -/
theorem hits (t : Nat) :
    test (view (row (program ms fs s) a b tail) t)=true ↔
      ∃j,t=tick j ∧ Gate.result (ms j) (runState fs s a b j).1 (runState fs s a b j).2=true := by
  rw [testIff]
  constructor
  · rintro ⟨i,e,v⟩
    have h : Mealy.visible (program ms fs s) i ∨ (program ms fs s i).1=6 ∨
        (program ms fs s i).1=9 := v.imp And.left (Or.imp And.left id)
    obtain ⟨j,rfl⟩ := restrict ms fs s i h
    exact ⟨j,by unfold tick;unfold index at e;omega,(reads ms fs s a b j).mp v⟩
  rintro ⟨j,rfl,h⟩
  exact ⟨index j,by unfold tick index;omega,(reads ms fs s a b j).mpr h⟩

end Rule30.DrumEast.Lamp.Branch.Filter
