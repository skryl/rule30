import Rule30.BobbinLogicTailArrival
import Rule30.BobbinLogicReturnSampleProgram

/-! Finite checks for asynchronous transitions between two whole
counter frames. The sweep delays on both sides are supplied, and
the cursor histories and intermediate layouts are unrestricted. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Arrival
open Sample (Rod Frame points)
set_option Elab.async false

def Pair (a b : State) (i j : Nat) :=
  (turns a j).ones≠[] ∧ turns a i=turns b j

instance (a b : State) (i j : Nat) : Decidable (Pair a b i j) := by
  unfold Pair
  infer_instance

variable {i j d : Nat}

theorem form (a : Rod) (e : Sample.enough i d) :
    ∃b : Rod,∀n,turns (a.atCount (d+n)) i=b.atCount n := by
  obtain ⟨b,t⟩ := Sample.repeated (a.tail d) i (fun s l =>
    Affine.hidden _ s d (by rw [l];exact e))
  exact ⟨b,fun n => by rw [Rod.advance,t];rfl⟩

theorem survives (a : Rod) (e : (a.atCount 0).ones≠[]) (n : Nat) :
    (a.atCount n).ones≠[] := by
  intro h
  have z : Stack.count 0=0 := rfl
  simp only [Rod.atCount,Rod.raw,z,Action.rep,List.append_eq_nil_iff] at e h
  apply e
  rw [h.1.1,h.2];rfl

theorem rows (a b : Rod) (s : j<i) (e : Sample.enough i d)
    (h : ∀n,n≤d+1 → Pair (a.atCount n) (b.atCount n) i j) (n : Nat) :
    Pair (a.atCount n) (b.atCount n) i j := by
  by_cases l : n<d
  · exact h n (by omega)
  have ej : Sample.enough j d := Nat.le_trans (Nat.le_of_lt s) e
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  obtain ⟨x,p⟩ := form a e
  obtain ⟨y,q⟩ := form b ej
  obtain ⟨w,u⟩ := form a ej
  have corner (z : Nat) (g : z≤1) : (w.atCount z).ones≠[] ∧ x.atCount z=y.atCount z := by
    rw [←p,←q,←u]
    exact h _ (by omega)
  rw [Pair,p,q,u]
  have r := corner 0 (by decide)
  exact ⟨survives w r.1 _,Rod.extends r.2 (corner 1 (by decide)).2 _⟩

def Pass (a b : Frame) (i j : Nat) := j<i ∧ ∀x y,Pair (a.load x y) (b.load x y) i j

def full (a b : Frame) (i j : Nat) : Bool :=
  decide (j<i) && (List.range (points i)).all fun x => (List.range (points i)).all fun y =>
    decide (Pair (a.load x y) (b.load x y) i j)

variable {a b : Frame}

theorem complete : full a b i j=true ↔ Pass a b i j := by
  simp only [full,Pass,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  refine ⟨fun ⟨l,f⟩ => ⟨l,?_⟩,fun ⟨l,f⟩ => ⟨l,fun x _ y _ => f x y⟩⟩
  intro x y
  let d := (2*i+2)/3
  have e : Sample.enough i d := by unfold Sample.enough d;omega
  rw [←Frame.fixedX,←Frame.fixedX]
  apply rows _ _ l e _ y
  intro m k
  rw [Frame.fixedX,Frame.fixedX,←Frame.fixedY,←Frame.fixedY]
  apply rows _ _ l e _ x
  intro n z
  rw [Frame.fixedY,Frame.fixedY]
  exact f _ (by unfold points d at *;omega) _ (by unfold points d at *;omega)

def few (a b : Frame) (i j : Nat) :=
  decide (j<i ∧ Pair (a.load 0 0) (b.load 0 0) i j ∧
    turns (a.load 1 0) i=turns (b.load 1 0) j ∧
    turns (a.load 0 1) i=turns (b.load 0 1) j)

theorem quick (f : Sample.idle a i=true) (g : Sample.idle b j=true)
    (k : Sample.idle a j=true) : few a b i j=true ↔ Pass a b i j := by
  rw [few,decide_eq_true_eq]
  refine ⟨?_,fun ⟨l,h⟩ => ⟨l,h 0 0,(h 1 0).2,(h 0 1).2⟩⟩
  rintro ⟨l,⟨z,r⟩,s,t⟩
  obtain ⟨u,p⟩ := Sample.sameForm f
  obtain ⟨v,q⟩ := Sample.sameForm g
  obtain ⟨w,y⟩ := Sample.sameForm k
  rw [y] at z
  have e : w.present=true := by
    simpa only [Frame.present,decide_eq_true_eq,Frame.load,show Stack.count 0=0 from rfl,
      Action.rep,List.append_nil] using z
  rw [p,q] at r s t
  exact ⟨l,fun x n => by rw [Pair,y,p,q];exact ⟨Frame.present_at e _ _,Sample.corners r s t _ _⟩⟩

def check (a b : Frame) (i j : Nat) : Bool :=
  if Sample.idle a i && Sample.idle b j && Sample.idle a j then few a b i j else full a b i j

theorem checked : check a b i j=true ↔ Pass a b i j := by
  unfold check
  split
  next h => simp only [Bool.and_eq_true] at h;exact quick h.1.1 h.1.2 h.2
  next => exact complete

theorem verified (h : check a b i j=true) (x y : Nat) :
    Ahead (a.load x y) (b.load x y) 1 := by
  obtain ⟨l,g⟩ := checked.mp h
  exact delayed l (g x y).1 (g x y).2

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Arrival
