import Rule30.CyclicScanChoiceCells

/-! Stationary input from the generated blocks. Each physical
occupancy mark chooses a pair of dates at the same receiver site.
Even with arbitrary preceding records the dates are strictly ordered. -/
namespace Rule30.CyclicScan.Choice
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

def collect {α : Type} (f : Nat → List α) (m i : Nat) : Nat → List α
  | 0 => []
  | k+1 => f (top m i)++collect f m (i+1) k

def store (y : Nat → Row) (j : Int) (d : Nat) :=
  let z := j-↑d+248
  if y 248 (z+2) then [y 248 z,y 248 (z+1)] else []
def due (y : Nat → Row) (j : Int) (d : Nat) :=
  if y d (j+2) then [d,d+6] else []
def sample (y : Nat → Row) (j : Int) (t : Nat) := y t j

def floorAt (m i : Nat) := 221*m+14076*i+100

theorem collect.ordered (y : Nat → Row) (j : Int) (m i k : Nat) :
    Ordered (floorAt m i) (floorAt m (i+k)) (collect (due y j) m i k) := by
  induction k generalizing i with
  | zero => simp [Ordered,collect]
  | succ k ih =>
    rw [collect,show i+(k+1)=i+1+k by omega]
    have d : Ordered (floorAt m i) (floorAt m (i+1)) (due y j (top m i)) := by
      rw [due]
      split
      · simp [Ordered];unfold floorAt top;omega
      simp [Ordered]
    exact d.join (ih (i+1)) (by unfold floorAt;omega) (by unfold floorAt;omega)

theorem collect.flow (r : Nat) (b : Bool) (w : Word) (base : Input) :
    let p := base++pairs w
    let m := p.length
    let y := stream r b p
    let j := headAt r m
    collect (store y j) m base.length w.length=w.flatMap put ∧
    (collect (due y j) m base.length w.length).map (sample y j)=w.flatMap put := by
  induction w generalizing base with
  | nil => exact ⟨rfl,rfl⟩
  | cons a w ih =>
    have f := ih (base++[(a,false)])
    dsimp only [List.length_cons]
    dsimp only at f
    rw [show (base++[(a,false)]).length=base.length+1 by simp,
      List.append_assoc,show [(a,false)]++pairs w=(a,false)::pairs w by rfl] at f
    rw [show pairs (a::w)=(a,false)::pairs w by rfl,collect,collect,List.map_append,
      f.1,f.2,List.flatMap_cons]
    obtain ⟨_,p,q,z⟩ := block r b base (pairs w) (a,false)
    rw [store,due,p.2.2,p.1,p.2.1,q.2.2]
    cases a
    · exact ⟨rfl,rfl⟩
    simp only [↓reduceIte,List.map_cons,List.map_nil,sample,q.1,z,put]
    exact ⟨True.intro,rfl⟩

theorem blocks (r : Nat) (b : Bool) (w : Word) :
    let y := orbit r b w
    let m := w.length
    let j := headAt r m
    let dates := collect (due y j) m 0 m
    let data := collect (store y j) m 0 m
    data=w.flatMap put ∧ dates.map (sample y j)=data ∧ Ordered 249 (Gate.stage m) dates := by
  have k := collect.flow r b w []
  simp only [List.nil_append,List.length_nil,pairs.length] at k
  have h : orbit r b w=stream r b (pairs w) := by rw [orbit,encoded,stream,pairs.length];rfl
  dsimp only
  rw [h,k.1,k.2]
  have f := collect.ordered (stream r b (pairs w)) (headAt r w.length) w.length 0 w.length
  refine ⟨rfl,rfl,f.1,?_⟩
  intro t ht
  have := f.2 t ht
  cases w with
  | nil => simp [collect] at ht
  | cons a w => simp only [List.length_cons] at *;unfold floorAt Gate.stage at *;omega

end Rule30.CyclicScan.Choice
