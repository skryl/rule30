import Rule30.HiddenTileDifferencePin

/-!
The data area is identical to the comparison encoder. Only the
length- and threshold-dependent lower area changes, including
the fixed seven short, two long and ten plain pieces.
-/
namespace Rule30.HiddenTile.Difference
open Pace Pace.Piece
open Balance (launch blanks image)

def endWord := image 0 (bend++blanks 10)
def start (k n : Nat) := gate k n+1362
def fixed (k n : Nat) (i : Int) :=
  if i<gate k n then rewind 0 (stop k n) (gate k n-i-1).toNat
  else endWord.testBit (i-gate k n).toNat

def board (k : Nat) (w : List Bool) : Row := fun i =>
  if i<start k w.length then fixed k w.length i else (Balance.code k).row w i

theorem lower (k : Nat) (w : List Bool) : Lower (board k w) k w.length := by
  intro i
  rw [board,if_pos (by unfold start;omega),fixed,if_pos (by omega),
    show (gate k w.length-(gate k w.length-↑i-1)-1).toNat=i by omega]

theorem joinCold {x : Row} {j : Int} {p : Nat} {a b : List Piece} (h : Cold x j p a)
    (l : Cold x (j-↑(width a)) (p+offset a) b) : Cold x j p (a++b) := by
  induction a generalizing p j with
  | nil => simpa only [width,offset,Nat.add_zero,Int.natCast_zero,Int.sub_zero] using l
  | cons c a ih =>
    rw [width,offset,←Nat.add_assoc,show j-↑(span c+width a)=j-↑(span c)-↑(width a) by omega] at l
    exact ⟨h.1,ih h.2 l⟩

theorem upper (k : Nat) (w : List Bool) : Calibrated (board k w) k w := by
  have e := Balance.installed k w
  have g := Balance.shape w (17*k)
  have edge : launch k w.length-↑(width (Balance.part w (17*k)))=start k w.length := by
    unfold start gate stop launch Balance.port Balance.time;omega
  have line : Cold (board k w) (launch k w.length) 0 (Balance.part w (17*k)) := by
    apply Balance.cold
    rw [edge]
    intro i hi
    rw [board,if_neg (by omega),Balance.encoded,Balance.board,if_neg (by
      unfold start gate stop Balance.port Balance.time;omega)]
    have c : Cold (Balance.raw k w) (launch k w.length) 0
        (Balance.part w (17*k)++Balance.tail) := e.1
    have z := Balance.strip c
    rw [edge] at z
    exact z i hi
  have rest : Cold (board k w) (start k w.length) 0 (bend++blanks 10) := by
    apply Balance.cold
    rw [show width (bend++blanks 10)=1362 by decide,
      show start k w.length-↑(1362:Nat)=gate k w.length by unfold start;omega]
    intro i hi
    rw [board,if_pos (by unfold start;omega),fixed,if_neg (by omega),
      show (gate k w.length+↑i-gate k w.length).toNat=i by omega]
    rfl
  rw [Calibrated,pathTo,lead,List.append_assoc]
  constructor
  · apply joinCold line
    rw [edge]
    exact rest.phase_eq (by omega)
  intro i hi
  rw [board,if_neg (by omega),Balance.encoded,Balance.board,if_neg (by unfold launch;omega)]
  exact e.2 i hi

def base (k n : Nat) : Int := -4*↑(stop k n)-22

def patch (k : Nat) (w : List Bool) :=
  List.ofFn fun i : Fin (launch k w.length+234-base k w.length).toNat =>
    board k w (base k w.length+↑i.val)

def west : Period := ⟨[false,true],by decide⟩

def code (k : Nat) : Encoding where
  left := west
  right := Station.code.right
  start := fun w => base k w.length
  data := patch k

theorem left (k : Nat) (w : List Bool) (i : Int) (hi : i<base k w.length) :
    board k w i=decide (i%2=0) := by
  unfold base at hi
  rw [board,if_pos (by unfold start gate;omega),fixed,if_pos (by unfold gate;omega),
    tail _ _ _ (by unfold gate;omega)]
  by_cases l : i%2=0
  · rw [decide_eq_true l,decide_eq_true (by unfold gate;omega)]
  rw [decide_eq_false l,decide_eq_false (by unfold gate;omega)]

theorem right (k : Nat) (w : List Bool) (i : Int) (hi : launch k w.length+234≤i) :
    board k w i=(tile false).testBit ((i-launch k w.length)%26).toNat := by
  rw [board,if_neg (by
    unfold start gate stop launch Balance.port Balance.time at *;omega),Balance.encoded]
  exact Balance.right _ _ _ hi

theorem encoded (k : Nat) (w : List Bool) : (code k).row w=board k w := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i hi
    rw [left _ _ _ hi]
    have e : ∀ j, west.read j=decide (j%2=1) := by
      intro j
      simp only [west,Period.read,List.get_eq_getElem]
      by_cases g : j%2=1
      · simp [g]
      simp [show j%2=0 by omega]
    rw [e]
    unfold base at *
    by_cases g : i%2=0
    · rw [decide_eq_true g,decide_eq_true (by omega)]
    rw [decide_eq_false g,decide_eq_false (by omega)]
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show base k w.length+↑(i-base k w.length).toNat=i by omega]
  rename_i high
  simp only [patch,List.length_ofFn] at high
  have g : base k w.length≤launch k w.length := by
    unfold launch Balance.port Balance.time base stop;omega
  rw [right _ _ _ (by omega)]
  simp only [Station.code,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,patch]
  congr 1;omega

end Rule30.HiddenTile.Difference
