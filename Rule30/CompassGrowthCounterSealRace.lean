import Rule30.CompassGrowthCounterSealRelay

/-!
A three-label two-counter comparator. Each complete pair consumes
one unit from each register. After the last such pair the next X
test separates the absorbing X-zero branch from a final Y-zero test.
Swapping the input registers leaves the selected date unchanged.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal.Race

def machine : Program 2 := fun q =>
  if q.val=0 then .decX 1 0 else if q.val=1 then .decY 0 2 else .halt

def row (x y : Nat) : State 2 := ⟨0,x,y⟩
def beginAt (x y : Nat) := row (x+1) (y+1)
def n (x y : Nat) := min x y+1
def mark (x y : Nat) := 2*n x y
def mass (x y : Nat) := total (beginAt x y)-mark x y
def stage (x y : Nat) := mount machine (beginAt x y) (mark x y) (n x y) 0 (mass x y)
def launch (x y : Nat) := (stage x y).extend false
def code := encode launch

theorem pair (x y j : Nat) :
    source machine (row (j+x) (j+y)) (2*j)=row x y := by
  unfold source
  induction j with
  | zero => simp [iterateSource]
  | succ j ih =>
    rw [Nat.succ_add,Nat.succ_add,Nat.mul_succ,iterateSource,iterateSource]
    exact ih

variable (x y : Nat)

def atStep := source machine (beginAt x y)

theorem even {j : Nat} (l : j≤n x y) :
    atStep x y (2*j)=row (x+1-j) (y+1-j) := by
  have a : j≤x+1 ∧ j≤y+1 := by unfold n at l;omega
  have e := pair (x+1-j) (y+1-j) j
  rw [Nat.add_sub_of_le a.1,Nat.add_sub_of_le a.2] at e
  exact e

theorem successor (j : Nat) :
    atStep x y (j+1)=Two.step machine (atStep x y j) :=
  Stop.successor _ _ _

theorem odd {j : Nat} (l : j<n x y) :
    atStep x y (2*j+1)=⟨1,x-j,y+1-j⟩ := by
  rw [successor,even x y (Nat.le_of_lt l)]
  unfold n at l
  rw [show x+1-j=x-j+1 by omega];rfl

theorem running {i : Nat} (g : i≤mark x y) : ¬Two.stopped machine (atStep x y i) := by
  unfold mark at g
  have h : i=2*(i/2) ∨ i=2*(i/2)+1 := by omega
  rcases h with a|a
  · rw [a,even x y (by omega)]
    exact fun v => by cases v
  rw [a,odd x y (by omega)]
  exact fun v => by cases v

theorem final : atStep x y (mark x y)=row (x-y) (y-x) := by
  rw [mark,even x y (Nat.le_refl _)]
  unfold n
  congr 1 <;> omega

theorem direct : Compare.Direct machine (beginAt x y) (mark x y) (n x y) 0 (mass x y) := by
  have a : Compare.current machine (beginAt x y) (mark x y)=row (x-y) (y-x) := final x y
  refine ⟨⟨Guard.location _ _ (by decide) _,?_,?_⟩,?_,?_,?_⟩
  · rw [Compare.active,a]
    change x-y+n x y=x+1
    unfold n;omega
  · rw [a];rfl
  · rw [a];rfl
  · rw [a]
    change x-y+(y-x)=x+1+(y+1)-2*(min x y+1)
    omega
  unfold mark n;omega

theorem proper : Mounted machine (beginAt x y) (mark x y) (stage x y) :=
  mounted (direct x y)

theorem swapped :
    (stage x y).delay=(stage y x).delay ∧ (stage x y).depth=(stage y x).depth := by
  have a : total (beginAt x y)=total (beginAt y x) := Nat.add_comm _ _
  have b : mark x y=mark y x := by unfold mark n;rw [Nat.min_comm]
  have q : mass x y=mass y x := by rw [mass,mass,a,b]
  have u : n x y=n y x := by unfold n;rw [Nat.min_comm]
  refine ⟨?_,?_⟩
  · rw [(proper x y).delay,(proper y x).delay,←(direct x y).timing,←(direct y x).timing,
      a,b,q,u]
    rfl
  change Guard.depth (Compare.index 2 (total (beginAt x y)) (mark x y))=_
  rw [a,b]
  rfl

theorem decided : (stage x y).result=decide (x≤y) := by
  have e := (proper x y).reading
  have a : Compare.current machine (beginAt x y) (mark x y)=row (x-y) (y-x) := final x y
  rw [Compare.active,a] at e
  change (stage x y).result=decide (x-y=0) at e
  rw [e,decide_eq_decide.mpr (by omega : x-y=0 ↔ x≤y)]

theorem exit (h : y<x) :
    atStep x y (mark x y+1)=⟨1,x-y-1,0⟩ ∧
      atStep x y (mark x y+2)=⟨2,x-y-1,0⟩ := by
  have a : atStep x y (mark x y+1)=⟨1,x-y-1,0⟩ := by
    rw [successor,final,show y-x=0 by omega]
    have f : ∀ d,Two.step machine (row (d+1) 0)=⟨1,d,0⟩ := fun _ => rfl
    exact (show row (x-y) 0=row ((x-y-1)+1) 0 by congr 1;omega) ▸
      f (x-y-1)
  exact ⟨a,by rw [successor,a];rfl⟩

theorem loop (h : x≤y) (j : Nat) :
    atStep x y (mark x y+j)=row 0 (y-x) := by
  induction j with
  | zero => rw [Nat.add_zero,final,show x-y=0 by omega]
  | succ j ih => rw [←Nat.add_assoc,successor,ih];rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal.Race
