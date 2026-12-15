import Rule30.WatchHeadCanalDualVeto

/-! One finite-data encoder for all lengths. Both the periodic
exterior and the start of the data are fixed, and the endpoint
depends on the length alone. -/
namespace Rule30.Cable.Dual
open Rotor.Front.Pair.Compass.Queue
open Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option maxRecDepth 4500

def width (n : Nat) := (summit n+6-Flare.site 0).toNat
def count (w : Tape) := (w.length-3)/4
def row (w : Tape) := start (count w) (w[0]?.getD false) (w[1]?.getD false)
def code : Encoding where
  left := Rounds.left
  right := ⟨[false],by decide⟩
  start _ := Flare.site 0
  data w := List.ofFn fun i : Fin (width (count w)) => row w (Flare.site 0+↑i.val)

variable (n : Nat) (a b : Bool)

theorem counted : count (raw n a b)=n := by rw [count,length,index];omega

theorem data : row (raw n a b)=start n a b := by rw [row,counted];rfl

theorem footprint :
    code.start (raw n a b)=9 ∧ (code.data (raw n a b)).length=width n := by
  refine ⟨rfl,?_⟩
  simp only [code,List.length_ofFn,counted]

theorem blank (i : Int) (e : summit n+6≤i) : start n a b i=false := by
  have g : (ref n).d+6≤i+delta n := by unfold summit at e;omega
  rw [upper n a b _ (by have := (bounds n).2;omega),
    (ref n).fixed _ _ (by omega)]
  change origin.row (2*skew n) (i+delta n)=false
  change origin.d+6≤i+delta n at g
  rw [origin.fixed _ _ (by omega)]
  change Flare.site 0+↑(0:Nat)+6≤i+delta n at g
  change Rounds.install 0 0x34 (i+delta n)=false
  rw [Rounds.install,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x34<2^6)
    (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem assemble (w : Tape) (x : Row) (e : row w=x)
    (l : Base x (Flare.site 0) 47) (r : ∀i≥summit (count w)+6,x i=false) : code.row w=x := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  rw [e]
  split
  · rename_i h
    rw [l _ h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show Flare.site 0+↑(i-Flare.site 0).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn,width] at h
  rw [r _ (by omega)]
  simp [Period.read]

theorem encoded : code.row (raw n a b)=start n a b := by
  apply assemble _ _ (data n a b) (base n a b)
  rw [counted]
  exact blank n a b

theorem common (a' b' : Bool) (i : Int) (e : i<142+72*↑(T n)) :
    code.row (raw n a b) i=code.row (raw n a' b') i := by
  rw [encoded,encoded,(calibrated n a b).west _ e,(calibrated n a' b').west _ e]

end Rule30.Cable.Dual
