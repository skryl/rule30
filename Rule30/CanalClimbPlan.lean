import Rule30.CanalClimbClock

/-! One board can support arbitrarily many possible stopping stations.
At each address reserve a separate block of cells. Earlier unused blocks
are shared by all subsequent candidates. -/
namespace Rule30.CanalClimb.Choice
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open QueueVeto.Contact
open CanalClimb.Return

def Agree (i j : Nat) (d : Int) := ∀ z≤d, stock i z=stock j z

/-- The designated idle row is stock m. Cells through d already belong
to the preceding blocks. Every later option must preserve them. -/
inductive Plan (m : Nat) : Int → List Nat → Prop where
  | nil {d : Int} (h : d<pin m) : Plan m d []
  | cons {d : Int} {i : Nat} {l : List Nat}
      (w : d<pin i) (e : Agree i m d) (r : Plan m (pin i) l) : Plan m d (i::l)

def Many (p : Nat → Prop) := ∀ a, ∃ i, a≤i ∧ p i

variable {p : Nat → Prop}

theorem select (f : Many p) (j : Int) :
    ∃ v : Bool, Many (fun k => p k ∧ stock k j=v) := by
  by_cases h : Many (fun k => p k ∧ stock k j=true)
  · exact ⟨true,h⟩
  refine ⟨false,?_⟩
  unfold Many at h
  obtain ⟨b,q⟩ := Classical.not_forall.mp h
  intro a
  obtain ⟨k,g,t⟩ := f (a+b)
  exact ⟨k,by omega,t,Bool.eq_false_iff.mpr (fun r => q ⟨k,by omega,t,r⟩)⟩

theorem west (i j : Nat) : Agree i j 0 := by
  intro k l
  obtain ⟨r,rfl⟩ : ∃ r : Nat,k=0-↑r := ⟨(-k).toNat,by omega⟩
  rw [background,background]

theorem common (d : Nat) (f : Many p) :
    ∃ q, Many q ∧ (∀ i,q i → p i) ∧ ∀ i j,q i → q j → Agree i j d := by
  induction d with
  | zero => exact ⟨p,f,fun _ h => h,fun i j _ _ => west i j⟩
  | succ d ih =>
    obtain ⟨q,a,b,e⟩ := ih
    obtain ⟨v,g⟩ := select a ↑(d+1:Nat)
    refine ⟨_,g,fun i t => b i t.1,?_⟩
    intro i j h k z l
    by_cases u : z≤↑d
    · exact e i j h.1 k.1 z u
    rw [show z=↑(d+1:Nat) by omega,h.2,k.2]

theorem choose (c d : Nat) (a : Many p) (e : ∀ i j,p i → p j → Agree i j d) :
    ∃ m l, p m ∧ Plan m d l ∧ l.length=c ∧ ∀ i∈l, p i := by
  induction c generalizing d p with
  | zero =>
    obtain ⟨m,u,h⟩ := a d
    exact ⟨m,[],h,.nil (by unfold pin;omega),rfl,by simp⟩
  | succ c ih =>
    obtain ⟨i,u,h⟩ := a d
    obtain ⟨q,g,k,b⟩ := common (139*i+135) a
    obtain ⟨m,l,v,r,t,w⟩ := ih _ g b
    rw [show ↑(139*i+135:Nat)=pin i by unfold pin;omega] at r
    refine ⟨m,i::l,k _ v,.cons (by unfold pin;omega) (e _ _ h (k _ v)) r,by simp [t],?_⟩
    intro j z
    rcases List.mem_cons.mp z with rfl|z
    · exact h
    exact k j (w j z)

theorem available (count earliest : Nat) :
    ∃ m l, Plan m 0 l ∧ l.length=count ∧ ∀ i∈l, earliest≤i := by
  obtain ⟨m,l,_,r,t,w⟩ := choose (p:=fun i => earliest≤i) count 0
    (fun a => ⟨a+earliest,by omega,by omega⟩) (fun i j _ _ => west i j)
  exact ⟨m,l,r,t,w⟩

end Rule30.CanalClimb.Choice
