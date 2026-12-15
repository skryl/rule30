import Rule30.CompassGrowthCounterScaleRead

/-!
One finite, blank-tailed launch suffices for every round. Each
observer step follows the actual unedited orbit. Its configuration
is the next ordinary instruction of the two-counter program.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale
open Ruler (frame add)
open Two (Config)

def left (x y : Nat) : Int := -2*↑(time (beginAt x y))
def seed (x y : Nat) := row (beginAt x y)
def patch (x y : Nat) := List.ofFn fun i : Fin (1-left x y).toNat =>
  seed x y (left x y+↑i.val)

def code : Encoding where
  left := Watched.code.right
  right := Watched.code.right
  start u := left (operands u).1 (operands u).2
  data u := patch (operands u).1 (operands u).2

theorem extent (p : Place) :
    row p (-2*(time p:Int))=true ∧ row p 0=true ∧
      ∀ i : Int, i< -2*(time p:Int) ∨ 0<i → row p i=false := by
  have a := Center.single.after (time p)
  have b := Pulse.dark (x:=Rule30.Counter.one) (j:=0)
    (fun i hi => by simp [Rule30.Counter.one,show i≠0 by omega]) (time p)
  refine ⟨?_,b.1.trans Center.single.1,?_⟩
  · rw [row,frame,show -2*(time p:Int)+↑(time p)=0-↑(time p) by omega]
    exact a.1
  intro i h
  rcases h with e|e
  · rw [row,frame]
    exact a.2 _ (by omega)
  exact b.2 i e

theorem prepare (x y : Nat) : code.row (Growth.input x y)=seed x y := by
  have e : operands (Growth.input x y)=(x,y) := by
    simp [operands,Growth.input,Pulse.parsed,Tally.digits_eq]
  have u : ∀ i, i<left x y ∨ 0<i → seed x y i=false := (extent _).2.2
  funext i
  rw [Encoding.row]
  simp only [code,e]
  split
  · rw [u _ (.inl (by assumption))]
    simp [Watched.code,Period.read]
  dsimp only
  split
  · simp only [patch,e,List.get_eq_getElem,List.getElem_ofFn]
    rw [show left x y+↑(i-left x y).toNat=i by omega]
  rename_i h
  simp only [patch,List.length_ofFn] at h
  rw [u _ (.inr (by omega))]
  simp [Watched.code,Period.read]

def visit (p : Place) := iterateSource next p
def elapsed (p : Place) (k : Nat) := time (visit p k)-time p
def config (cut : Bool) (x y : Nat) := iterateSource (Two.step (program cut)) (initial x y)

theorem traces {p : Place} (h : Valid p) (k : Nat) :
    let q := visit p k
    Valid q ∧ time p+k≤time q ∧
      iterateSource follow (row p,p.mass) k=(row q,q.mass) ∧
      report q=iterateSource (Two.step (program false)) (report p) k := by
  induction k generalizing p with
  | zero => exact ⟨h,Nat.le_refl _,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨a,b,c,d⟩ := ih (fresh h)
    have e := progress h
    change Valid (visit (next p) k) ∧ time p+(k+1)≤time (visit (next p) k) ∧ _
    refine ⟨a,by omega,?_,?_⟩
    · rw [iterateSource,advance h]
      exact c
    rw [iterateSource,instruction h]
    exact d

theorem successor (p : Place) (k : Nat) : visit p (k+1)=next (visit p k) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => exact ih _

theorem scheduled {p : Place} (h : Valid p) (k : Nat) :
    let q := visit p k
    let w := watch (row q) q.mass
    k≤elapsed p k ∧ 0<delay q.mass w ∧
      elapsed p k+delay q.mass w=elapsed p (k+1) ∧
      frame (row p) (elapsed p k)=row q := by
  obtain ⟨a,b,_⟩ := traces h k
  have e := (step a).2.1
  dsimp only
  rw [(route_live a).2]
  unfold elapsed
  refine ⟨by omega,(step a).1,?_,?_⟩
  · rw [successor];omega
  rw [row,←add,show time p+(time (visit p k)-time p)=time (visit p k) by omega,row]

theorem loop (x y k : Nat) :
    let p := beginAt x y
    let z := code.row (Growth.input x y)
    let q := visit p k
    let t := elapsed p k
    let u := frame z t
    let w := watch u q.mass
    iterateSource follow (z,x+y+1) k=(u,q.mass) ∧
      read u q.mass=config false x y k ∧
      w=expect q ∧ 0<delay q.mass w ∧ t+delay q.mass w=elapsed p (k+1) := by
  obtain ⟨h,g⟩ := installed x y
  obtain ⟨v,_,a,b⟩ := traces h k
  obtain ⟨_,f,d,e⟩ := scheduled h k
  dsimp only
  rw [prepare,seed,e]
  rw [g] at b
  exact ⟨a,(readout v).trans b,observed v,f,d⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale
