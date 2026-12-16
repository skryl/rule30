import Rule30.CompassGrowthCounterRacePairTagShiftClock

/-!
The fixed installation may perform the same 97 local updates
on every input. Pad both ends so the period-143 left exterior
retains its phase. The western and eastern data still depend
on disjoint input parameters after this preparation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
open Queue.Flare (bit)

def launch (n : Nat) (p : Option Nat) := run (field n p) 97
def leftEnd (n : Nat) := Race.start (n+1)-208
def rightEnd (n : Nat) := stopAt n+97

@[irreducible] def data (n : Nat) (p : Option Nat) :=
  List.ofFn fun i : Fin (rightEnd n-leftEnd n).toNat =>
    launch n p (leftEnd n+↑i.val)

def board : Encoding where
  left := Stop.exterior
  right := Watched.code.right
  start w := leftEnd (number w)
  data w := data (number w) (cursor w)

variable {n m k : Nat} {p q : Option Nat} {j : Int}

private theorem low (h : legal n p) (l : j<leftEnd n) :
    launch n p j=bit (12+39*↑(97:Nat)+j) := by
  have e : launch n p j=run ether 97 j := by
    apply light_cone
    intro i _ b
    exact below h _ (by unfold leftEnd at l;omega)
  rw [e,periodic]

theorem high_blank (n : Nat) (p : Option Nat) (t : Nat) (j : Int)
    (l : stopAt n+↑t≤j) : run (field n p) t j=false := by
  induction t generalizing j with
  | zero => rw [run,beyond n p _ (by omega)]
  | succ t ih =>
    rw [run,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)];rfl

theorem prepared {w : Tape} (a : number w=n) (b : cursor w=p) (h : legal n p) :
    board.row w=launch n p := by
  funext j
  rw [Encoding.row]
  dsimp only [board]
  rw [a,b]
  split
  · rename_i l
    rw [Stop.exterior_read,low h l]
    apply Queue.Flare.same
    unfold leftEnd Race.start at *
    omega
  split
  · simp only [data,List.get_eq_getElem,List.getElem_ofFn]
    rw [show leftEnd n+↑(j-leftEnd n).toNat=j by omega]
  rename_i l
  simp only [data,List.length_ofFn] at l
  rw [launch,high_blank n p 97 j (by unfold rightEnd at l;omega)]
  simp [Watched.code,Period.read]

theorem prepared_dry (n : Nat) : board.row (finite n)=run (dry n) 97 := by
  rw [prepared (plain_code n).1 (plain_code n).2 (by simp [legal]),launch,field]

theorem prepared_wet (h : k≤n) : board.row (extra n k)=run (wet n k) 97 := by
  rw [prepared (marked_code h).1 (marked_code h).2 (by simp [legal,h]),launch,field]

theorem west (h : legal n p) (l : j<0) :
    launch n p j=run (match p with | none => ether | some k => lower (k+1)) 97 j := by
  cases p with
  | none => exact before _ _ (by unfold head amount;omega)
  | some k =>
    have g := h k rfl
    exact beneath (by unfold amount;omega : k+1<amount n)
      (by unfold change;omega) (by omega)

theorem east (n : Nat) (p : Option Nat) (l : 0≤j) :
    launch n p j=run (dry n) 97 j := by
  cases p with
  | none => rfl
  | some k => exact above _ _ _ (by unfold right change;omega)

theorem independent (h : legal n p) (g : legal m p) (q : Option Nat) (j : Int) :
    (j<0 → launch n p j=launch m p j) ∧
    (0≤j → launch n p j=launch n q j) :=
  by
    constructor
    · intro l;rw [west h l,west g l];cases p <;> rfl
    intro l;rw [east n p l,east n q l]

theorem common (h : k≤n) :
    board.start (extra n k)=board.start (finite n) ∧
    (board.data (extra n k)).length=(board.data (finite n)).length := by
  have f (a : Nat) (p : Option Nat) : (data a p).length=(rightEnd a-leftEnd a).toNat := by
    simp only [data,List.length_ofFn]
  dsimp only [board]
  rw [(marked_code h).1,(plain_code n).1,f,f]
  exact ⟨rfl,rfl⟩

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
