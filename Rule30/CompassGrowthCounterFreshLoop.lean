import Rule30.CompassGrowthCounterFreshStep

/-!
Finite input, active instruction readout, strictly positive times
and all rounds of the fresh-source observer.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale.Fresh
open Ruler (frame add)

def state (u : Record) := iterateSource follow u
def elapsed (u : Record) : Nat → Nat
  | 0 => 0
  | k+1 => u.delay+elapsed (follow u) k

variable {u : Record} {p : Place}

theorem Legal.readout (g : Legal u p) : u.read=report p ∧ u.watch=expect p := by
  obtain ⟨v,_,_,h,rfl⟩ := g
  exact ⟨(h.values v).2.1,h.observed v⟩

theorem Legal.trajectory (g : Legal u p) (k : Nat) :
    let v := state u k
    let t := elapsed u k
    Legal v (visit p k) ∧ v.data=frame u.data t ∧ k≤t ∧
      v.read=iterateSource (Two.step (program false)) (report p) k ∧
      v.watch=expect (visit p k) := by
  induction k generalizing u p with
  | zero =>
    exact ⟨g,(Ruler.origin _).symm,Nat.le_refl _,g.readout⟩
  | succ k ih =>
    obtain ⟨l,f⟩ := g.advance
    obtain ⟨a,b,c,d,e⟩ := ih f
    refine ⟨a,?_,?_,?_,e⟩
    · rw [elapsed,add,←physical]
      exact b
    · rw [elapsed];omega
    rw [iterateSource,instruction g.1]
    exact d

theorem Legal.schedule (g : Legal u p) (k : Nat) :
    0<(state u k).delay ∧ elapsed u k+(state u k).delay=elapsed u (k+1) := by
  refine ⟨(g.trajectory k).1.advance.1,?_⟩
  induction k generalizing u p with
  | zero => simp [elapsed,state,iterateSource]
  | succ k ih =>
    have e := ih g.advance.2
    change elapsed u (k+1)+(state (follow u) k).delay=elapsed u (k+1+1)
    rw [elapsed,Nat.add_assoc,e]
    rfl

def beginAt (x y : Nat) := enter Rule30.Counter.one 0 (x+y+1) (2*y+1)

theorem installed (x y : Nat) : Legal (beginAt x y) (Scale.beginAt x y) := by
  rw [beginAt,single.entered]
  exact single.registered (Scale.installed x y).1

theorem extent (x y : Nat) : Ready (beginAt x y).data (beginAt x y).edge :=
  single.after _

def patch (f : Nat → Nat → Record) (x y : Nat) :=
  let u := f x y
  List.ofFn fun i : Fin (1-u.edge).toNat => u.data (u.edge+↑i.val)

def encode (f : Nat → Nat → Record) : Encoding where
  left := Watched.code.right
  right := Watched.code.right
  start a := (f (operands a).1 (operands a).2).edge
  data a := patch f (operands a).1 (operands a).2

def code := encode beginAt

theorem assembled (f : Nat → Nat → Record) (x y : Nat)
    (g : Ready (f x y).data (f x y).edge) :
    (encode f).row (Growth.input x y)=(f x y).data := by
  have e : operands (Growth.input x y)=(x,y) := by
    simp [operands,Growth.input,Pulse.parsed,Tally.digits_eq]
  funext i
  rw [Encoding.row]
  simp only [encode,e]
  split
  · rw [g.edge.2 _ (by assumption)]
    simp [Watched.code,Period.read]
  dsimp only
  split
  · simp only [patch,e,List.get_eq_getElem,List.getElem_ofFn]
    rw [show (f x y).edge+↑(i-(f x y).edge).toNat=i by omega]
  rename_i h
  simp only [patch,List.length_ofFn] at h
  rw [g.high _ (by omega)]
  simp [Watched.code,Period.read]

theorem prepare (x y : Nat) :
    code.row (Growth.input x y)=(beginAt x y).data :=
  assembled beginAt x y (extent x y)

theorem loop (x y k : Nat) :
    let v := beginAt x y
    let u := state v k
    u.data=frame (code.row (Growth.input x y)) (elapsed v k) ∧
      u.read=config false x y k ∧
      u.watch=expect (visit (Scale.beginAt x y) k) ∧
      0<u.delay ∧ elapsed v k+u.delay=elapsed v (k+1) := by
  obtain ⟨_,b,_,d,e⟩ := (installed x y).trajectory k
  rw [(Scale.installed x y).2] at d
  rw [prepare]
  exact ⟨b,d,e,(installed x y).schedule k⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale.Fresh
