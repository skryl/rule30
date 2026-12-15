import Rule30.CompassBellCrestRibbonSource

/-!
Each pair occupies one period. The four low sites in a period start
unchanged. An eight-site cap protects the intact background. Beyond
it we retain the input and a marker for proving state uniqueness.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon
open Pulse (Word)
open Queue.Flare
open Relay (anchor capAt endAt field Cell ordinary background interval geometry)
open Center.Reverse (word)

def size (w : Word) := w.length+2
def data (w : Word) (k : Nat) := slot (layout w) k
def patternAt (w : Word) (j : Int) :=
  let k := (j-9).toNat/143
  let z := data w k
  field z.1 z.2 (j-anchor k)

def record (w : Word) : Int := capAt (size w)+8
def board (w : Word) : Row := fun j =>
  if j<capAt (size w) then patternAt w j else
  if j<record w then (176:Nat).testBit (j-capAt (size w)).toNat else
  if j<record w+↑w.length then w[(j-record w).toNat]?.getD false
  else decide (j=endAt (size w))

def code : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start := fun _ => 9
  data w := List.ofFn fun i : Fin (endAt (size w)-8).toNat => board w (9+↑i.val)

theorem lower (w : Word) (j : Int) (e : j<9) :
    board w j=bit (47+(j-9)) := by
  have h := interval (size w)
  rw [board,if_pos (by omega),patternAt]
  rw [show (j-9).toNat/143=0 by omega,field,(interval 0).1,
    if_neg (by omega),if_neg (by omega)]
  simp

theorem upper (w : Word) (j : Int) (e : record w+↑w.length≤j) :
    board w j=decide (j=endAt (size w)) := by
  have h : record w=capAt (size w)+8 := rfl
  rw [board,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem encoded (w : Word) : code.row w=board w := by
  funext j
  have g := geometry (size w)
  have u : record w=capAt (size w)+8 := rfl
  have a : size w=w.length+2 := rfl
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
  rw [upper _ _ (by omega),decide_eq_false (by omega)]
  exact (show ∀ k, Watched.code.right.read k=false by intro k;simp [Watched.code,Period.read]) _

theorem original (w : Word) (k : Nat) (h : k<w.length) :
    board w (record w+↑k)=w[k] := by
  have u : record w=capAt (size w)+8 := rfl
  rw [board,if_neg (by omega),if_neg (by omega),if_pos (by omega),
    show (record w+↑k-record w).toNat=k by omega,List.getElem?_eq_getElem h]
  rfl

theorem budget (w : Word) :
    code.left.bits.length=143 ∧ code.right.bits.length=1 ∧
      code.start w=9 ∧ (code.data w).length=4647+1606*w.length := by
  refine ⟨by change Rounds.left.bits.length=143;simp only [Rounds.left,List.length_ofFn],rfl,rfl,?_⟩
  simp only [code,List.length_ofFn,(geometry _).2,size]
  omega

theorem undisturbed (w : Word) (i : Nat)
    (h : ∀ k<i, data w k=normal) (j : Int)
    (l : j<anchor i) (g : j<capAt (size w)) :
    board w j=bit (47+(j-9)) := by
  by_cases e : j<9
  · exact lower w j e
  have a := (interval i).1
  rw [board,if_pos g,patternAt]
  rw [h _ (by omega),normal,ordinary,background]

theorem selected (w : Word) (i : Nat) (v : i≤size w)
    (h : ∀ k<i, data w k=normal) :
    Cell (board w) (anchor i) (data w i).1 (data w i).2 := by
  intro j l
  have u := interval (size w)
  have r := (interval i).1
  have g : j<capAt (size w) := by omega
  by_cases e : j<anchor i
  · rw [undisturbed w i h j e g,field,if_neg (by omega),if_neg (by omega),background]
  rw [board,if_pos g,patternAt]
  rw [show (j-9).toNat/143=i by omega]

theorem shielded (w : Word) (h : ∀ k, data w k=normal) :
    Socket (board w) (9+22*size w) ∧ board w (terminal (9+22*size w))=true := by
  have a := (interval (size w)).2
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j l
    change j<capAt (size w) at l
    change board w j=bit (18+(j-capAt (size w)))
    rw [board,if_pos l,patternAt]
    rw [h,normal,ordinary,background]
    exact same (by omega)
  · let r := capAt (size w)
    change word (board w) r 7=48
    have q (d : Int) (lo : 0≤d) (hi : d<8) :
        board w (r+d)=(176:Nat).testBit d.toNat := by
      unfold r
      rw [board,record,if_neg (by omega),if_pos (by omega),show capAt (size w)+d-capAt (size w)=d by omega]
    have z : board w r=false := by simpa only [Int.add_zero] using q 0 (by decide) (by decide)
    rw [word,word,word,word,word,word,word,word,z]
    simp only [Int.add_assoc]
    rw [q _ (by decide) (by decide),q _ (by decide) (by decide),q _ (by decide) (by decide),
       q _ (by decide) (by decide),q _ (by decide) (by decide),q _ (by decide) (by decide)]
    decide
  change board w (capAt (size w)+7)=true
  rw [board,record,if_neg (by omega),if_pos (by omega),show capAt (size w)+7-capAt (size w)=7 by omega]
  decide

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon
