import Rule30.CompassBellCrestRelayCell
import Rule30.CompassBellCrestRelaySource
import Rule30.CompassQueueFlareLoad

/-!
One period per potential generated mark. The encoder copies the bits
at input positions 0, 3, 6, ... into separate periods. It never finds
the first differing bit. A high terminal protects the quiet case.
An isolated right marker is reserved for a passive state readout.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
open Pulse (Word)
open Queue.Flare
open Center.Reverse (word)

def size (w : Word) := w.length/3
def anchor (k : Nat) := site (11*k)
def capAt (n : Nat) := gate (9+22*n)
def endAt (n : Nat) := capAt n+1320*(↑n+1)

def data (w : Word) (i : Nat) : Bool × Bool :=
  if i=0 then (w.head?.getD false,true)
  else (false,w[3*i]?.getD true)

def patternAt (w : Word) (j : Int) :=
  let n := size w
  let k := (j-anchor n).toNat/143
  let z := data w k
  field z.1 z.2 (j-anchor (n+k))

def board (w : Word) : Row := fun j =>
  if j<capAt (size w) then patternAt w j else
  if j<capAt (size w)+8 then (176:Nat).testBit (j-capAt (size w)).toNat
  else decide (j=endAt (size w))

def code : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start := fun _ => 9
  data w := List.ofFn fun i : Fin (endAt (size w)-8).toNat => board w (9+↑i.val)

theorem interval (n : Nat) : anchor n=9+143*↑n ∧ capAt n=123+286*↑n := by
  unfold anchor site capAt gate;omega

theorem background (j : Int) (k : Nat) :
    bit (47+(j-anchor k))=bit (47+(j-9)) := by
  apply same
  rw [(interval k).1]
  omega

theorem lower (w : Word) (j : Int) (e : j<anchor (size w)) :
    board w j=bit (47+(j-9)) := by
  have h := interval (size w)
  rw [board,if_pos (by omega),patternAt]
  rw [show (j-anchor (size w)).toNat/143=0 by omega,Nat.add_zero,field,
    if_neg (by omega),if_neg (by omega),background]

theorem upper (w : Word) (j : Int) (e : capAt (size w)+8≤j) :
    board w j=decide (j=endAt (size w)) := by
  rw [board,if_neg (by omega),if_neg (by omega)]

theorem encoded (w : Word) : code.row w=board w := by
  funext j
  have g := interval (size w)
  rw [Encoding.row]
  dsimp only [code]
  split
  · rw [lower _ _ (by omega)]
    simp only [Rounds.left,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    exact same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,show 9+↑(j-9).toNat=j by omega]
  rename_i e
  rw [List.length_ofFn] at e
  unfold endAt at e
  rw [upper _ _ (by omega),decide_eq_false (by unfold endAt;omega)]
  exact (show ∀ k, Watched.code.right.read k=false by intro k;simp [Watched.code,Period.read]) _

theorem scale (b : Bool) (v : Word) (c : Bool) : size (tape b v c)=v.length+1 := by
  rw [size,lengths];omega

private theorem stride (v : Word) (c : Bool) (j : Nat) :
    (blocks v++[c])[3*j]?=(v++[c])[j]? := by
  induction v generalizing j with
  | nil =>
    cases j with
    | zero => rfl
    | succ j => rw [List.getElem?_eq_none (by simp [blocks];omega),List.getElem?_eq_none (by simp)]
  | cons b v ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [show 3*(j+1)=3*j+3 by omega]
      exact ih j

theorem copied (b : Bool) (v : Word) (c : Bool) (j : Nat) :
    let z := data (tape b v c) j
    (z.1 || !z.2)=true ↔ Fault b (v++[c]) j := by
  cases j with
  | zero => cases b <;> simp [Fault,data,tape,blocks,Queue.Flare.Relay.block]
  | succ j =>
    have e := stride (b::v) c (j+1)
    change (tape b v c)[3*(j+1)]?=(v++[c])[j]? at e
    rw [data,if_neg (by omega),e,Fault]
    cases (v++[c])[j]? with
    | none => simp
    | some d => cases d <;> decide

theorem undisturbed (w : Word) (i : Nat)
    (h : ∀ k<i, data w k=(false,true)) (j : Int)
    (l : j<anchor (size w+i)) (g : j<capAt (size w)) :
    board w j=bit (47+(j-9)) := by
  by_cases e : j<anchor (size w)
  · exact lower w j e
  have a := (interval (size w)).1
  have f := (interval (size w+i)).1
  rw [board,if_pos g,patternAt]
  rw [h _ (by omega),ordinary,background]

theorem selected (w : Word) (i : Nat) (v : i≤size w)
    (h : ∀ k<i, data w k=(false,true)) :
    Cell (board w) (anchor (size w+i)) (data w i).1 (data w i).2 := by
  intro j l
  have u := interval (size w)
  have r := (interval (size w+i)).1
  have g : j<capAt (size w) := by omega
  by_cases e : j<anchor (size w+i)
  · rw [undisturbed w i h j e g,field,if_neg (by omega),if_neg (by omega),background]
  rw [board,if_pos g,patternAt]
  rw [show (j-anchor (size w)).toNat/143=i by omega]

theorem shielded (w : Word) (h : ∀ k, data w k=(false,true)) :
    Socket (board w) (9+22*size w) ∧ board w (terminal (9+22*size w))=true := by
  have a := (interval (size w)).2
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j l
    change j<capAt (size w) at l
    change board w j=bit (18+(j-capAt (size w)))
    rw [board,if_pos l,patternAt]
    rw [h,ordinary,background]
    exact same (by omega)
  · let r := capAt (size w)
    change word (board w) r 7=48
    have q (d : Int) (lo : 0≤d) (hi : d<8) :
        board w (r+d)=(176:Nat).testBit d.toNat := by
      unfold r
      rw [board,if_neg (by omega),if_pos (by omega),show capAt (size w)+d-capAt (size w)=d by omega]
    have z : board w r=false := by simpa only [Int.add_zero] using q 0 (by decide) (by decide)
    rw [word,word,word,word,word,word,word,word,z]
    simp only [Int.add_assoc]
    rw [q _ (by decide) (by decide),q _ (by decide) (by decide),q _ (by decide) (by decide),
       q _ (by decide) (by decide),q _ (by decide) (by decide),q _ (by decide) (by decide)]
    decide
  change board w (capAt (size w)+7)=true
  rw [board,if_neg (by omega),if_pos (by omega),show capAt (size w)+7-capAt (size w)=7 by omega]
  decide

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
