import Rule30.CompassGrowthCounterRacePairTagSim

/-!
A common interval at each size, independent of the final one or two
input symbols. Decoding the shape uses the length and last symbol.
Only the three displayed input forms are asserted to work.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
open Stop (detector)

def number (w : Tape) := w.length/78-1
def kind (w : Tape) : Kind :=
  if w.length%78=2 then some true else if w.getLast?=some true then some false else none

def beginAt (n : Nat) := Cancel.start (n+1)
def endAt (n : Nat) := head (n+2)+3
def width (n : Nat) := (endAt n-beginAt n).toNat

@[irreducible] def data (n : Nat) (k : Kind) :=
  List.ofFn fun i : Fin (width n) => seed n k (beginAt n+i.val)

def code : Encoding where
  left := Stop.exterior
  right := Watched.code.right
  start w := beginAt (number w)
  data w := data (number w) (kind w)

theorem size (w : Tape) (r : Nat) : (pad r w).length=3*r+w.length := by
  induction r with
  | zero => simp [pad]
  | succ r ih => simp [pad,ih];omega

theorem end_pad (r : Nat) (b : Bool) :
    (pad r [b]).getLast?=some b := by
  induction r with
  | zero => simp [pad]
  | succ r ih => simp [pad,List.getLast?_cons,ih]

theorem shape (n : Nat) (k : Kind) : number (input n k)=n ∧ kind (input n k)=k := by
  rcases k with _|(_|_)
  · simp only [number,kind,input,tail,size,end_pad,loops,List.length_cons,List.length_nil]
    rw [if_neg (by omega),if_neg (by decide)]
    exact ⟨by omega,rfl⟩
  · simp only [number,kind,input,tail,pair,if_false, Bool.false_eq_true,size,end_pad,
      loops,List.length_cons,List.length_nil]
    rw [if_neg (by omega),if_pos trivial]
    exact ⟨by omega,rfl⟩
  simp only [number,kind,input,tail,pair,if_true,size,loops,List.length_cons,List.length_nil]
  rw [if_pos (by omega)]
  exact ⟨by omega,rfl⟩

theorem outside (n : Nat) (k : Kind) (j : Int) (l : j<beginAt n) :
    seed n k j=ether j := by
  have a : j<Cancel.start n := by unfold beginAt Cancel.start at *;omega
  rcases k with _|(_|_)
  · rw [seed,if_neg (by decide)]
    exact Cancel.outside (n+1) n j l
  · rw [seed,if_neg (by decide)]
    exact Cancel.outside _ _ _ a
  rw [seed,if_pos rfl,switched,Growth.replace,if_neg (by
    unfold wire head;unfold Cancel.start at a;omega)]
  exact Cancel.outside _ _ _ a

theorem beyond (n : Nat) (k : Kind) (j : Int) (l : endAt n≤j) :
    seed n k j=false := by
  rcases k with _|(_|_)
  · rw [seed,if_neg (by decide)]
    exact Cancel.blank (n+1) n j (by unfold endAt head at *;omega)
  · rw [seed,if_neg (by decide)]
    exact Cancel.blank n (n+1) _ l
  rw [seed,if_pos rfl,switched,Growth.replace,if_neg (by
    unfold wire head;unfold endAt head at l;omega)]
  exact Cancel.blank n (n+1) _ l

theorem uniform (n : Nat) (k : Kind) :
    code.start (input n k)=beginAt n ∧ (code.data (input n k)).length=width n := by
  dsimp only [code]
  rw [(shape n k).1,data,List.length_ofFn]
  exact ⟨rfl,rfl⟩

theorem encoded (n : Nat) (k : Kind) : code.row (input n k)=seed n k := by
  funext j
  obtain ⟨a,b⟩ := shape n k
  rw [Encoding.row]
  dsimp only [code]
  rw [a,b]
  split
  · rename_i h
    rw [Stop.exterior_read,outside _ _ _ h,ether]
    apply Queue.Flare.same
    unfold beginAt Cancel.start at *
    omega
  split
  · simp only [data,List.get_eq_getElem,List.getElem_ofFn]
    rw [show beginAt n+↑(j-beginAt n).toNat=j by omega]
  rename_i h
  simp only [data,List.length_ofFn,width] at h
  rw [beyond _ _ _ (by omega)]
  simp [Watched.code,Period.read]

theorem one_input (n : Nat) :
    let cold := code.row (input n (some false))
    let hot := code.row (input n (some true))
    cold (wire n)=false ∧ hot (wire n)=true ∧ ∀j,j≠wire n → hot j=cold j := by
  rw [encoded,encoded]
  exact single n

theorem result (n : Nat) (k : Kind) :
    let z := code.row (input n k)
    let c := CTS.initial program (input n k)
    simulation.Rel c z ∧ (Halts CTS.next CTS.halted c ↔ detector.eventually z) ∧
    (Halts CTS.next CTS.halted c ↔ ∃t,flash z t) ∧
    (Halts CTS.next CTS.halted c ↔ k≠some true) := by
  rw [encoded]
  have h := (correct n k).trans (signal n k)
  exact ⟨installed n k,correct n k,h.trans (temporal n k).symm,h⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
