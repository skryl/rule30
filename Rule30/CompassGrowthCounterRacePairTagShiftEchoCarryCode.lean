import Rule30.CompassGrowthCounterRacePairTagShiftEchoCarryGate

/-!
Uniform patch encoding from the ordinary source input.
Changing the second component y at fixed x changes exactly
one site. The seed length and exterior phases are common to
all four possible inputs at each size.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Lap
namespace Carry
namespace Wall
open Queue.Flare (bit Base)

def low (n : Nat) : Int :=
  4-32*↑(date n)-(Cancel.color 10-71*↑(date n)-18)%143

@[irreducible] def patch (n : Nat) (y x : Bool) :=
  List.ofFn fun i : Fin (edge n+1-low n).toNat => seed n y x (low n+↑i.val)

def index (w : Tape) := w.length/144-1

def code : Encoding where
  left := Stop.exterior
  right := blank
  start w := low (index w)
  data w := patch (index w) (w[1]?.getD false) (w[3]?.getD false)

variable {n t : Nat} {i : Int} {x y : Bool}

theorem exterior (n : Nat) (x : Bool) :
    Base (foundation n x) (4-32*↑(date n)) (Cancel.color 10-71*↑(date n)) := by
  apply Queue.Flare.Back.past
  rw [(prepared n x).1]
  exact (ready x).1

theorem left (l : i<low n) (y x : Bool) :
    seed n y x i=bit (17-↑(low n-i-1).toNat) := by
  have p := offset n
  rw [(independent n y x).2.1 _ (by unfold low at l;omega),
    exterior n x i (by unfold low at l;omega)]
  apply Queue.Flare.same
  unfold low at *
  omega

theorem parse (n : Nat) (y x : Bool) :
    let w := wordIn n y x
    index w=n ∧ w[1]?.getD false=y ∧ w[3]?.getD false=x := by
  refine ⟨?_,rfl,rfl⟩
  rw [wordIn,index,Carry.length,length]
  omega

theorem installed (n : Nat) (y x : Bool) : code.row (wordIn n y x)=seed n y x := by
  obtain ⟨a,b,c⟩ := parse n y x
  funext i
  rw [Encoding.row]
  dsimp only [code]
  rw [a,b,c]
  split
  · rename_i l
    rw [Stop.exterior_read,left l]
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show low n+↑(i-low n).toNat=i by omega]
  rename_i p
  simp only [patch,List.length_ofFn] at p
  rw [(Edge.empty (launch n y x)) i (by omega)]
  simp [blank,Period.read]

theorem same_shape (n : Nat) (y x b a : Bool) :
    let w := wordIn n y x
    let v := wordIn n b a
    code.start w=code.start v ∧ (code.data w).length=(code.data v).length := by
  dsimp only [code]
  simp only [patch,List.length_ofFn,(parse n y x).1,(parse n b a).1]
  exact ⟨trivial,trivial⟩

theorem separate (n : Nat) (y x b a : Bool) (i : Int) :
    (i=edge n-1 → code.row (wordIn n y x) i=code.row (wordIn n y a) i) ∧
    (i≠edge n-1 → code.row (wordIn n y x) i=code.row (wordIn n b x) i) := by
  rw [installed,installed,installed]
  constructor
  · intro h
    rw [h,(independent n y x).1,(independent n y a).1]
  intro h
  rw [(independent n y x).2.1 i h,(independent n b x).2.1 i h]

theorem transition (n : Nat) (y x : Bool) :
    let z := code.row (wordIn n y x)
    code.row (wordIn n (!y) x)=Payload.flip z (edge n-1) ∧
      (detector.eventually z ↔ ¬detector.eventually (Payload.flip z (edge n-1))) := by
  dsimp only
  rw [installed,installed,←(independent n y x).2.2,verdict,verdict]
  refine ⟨rfl,?_⟩
  cases x <;> cases y <;> decide

end Wall

end Carry

end Lap

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
