import Rule30.CompassQueueFlarePanelCell

/-! The original Ribbon pairs and the record above the cap
stay intact. The four sites 14 through 17 in each period fill
in the extra copies. No search for a discrepancy is needed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Panel
open Pulse (Word)
open Queue.Flare
open Relay (anchor capAt endAt interval background geometry)
open Ribbon (size data record normal layout Fault Clean)

def patternAt (w : Word) (j : Int) :=
  let k := (j-9).toNat/143
  patch (odd k) (data w k).1 (data w k).2 (j-anchor k)

def board (w : Word) : Row := fun j =>
  if j<capAt (size w) then patternAt w j else Ribbon.board w j

def code : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start := fun _ => 9
  data w := List.ofFn fun i : Fin (endAt (size w)-8).toNat => board w (9+↑i.val)

theorem lower (w : Word) (j : Int) (e : j<9) :
    board w j=bit (47+(j-9)) := by
  have h := interval (size w)
  rw [board,if_pos (by omega),patternAt]
  rw [show (j-9).toNat/143=0 by omega,patch,(interval 0).1,
    if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  simp

theorem tail (w : Word) (j : Int) (e : capAt (size w)≤j) :
    board w j=Ribbon.board w j := by rw [board,if_neg (by omega)]

theorem upper (w : Word) (j : Int) (e : record w+↑w.length≤j) :
    board w j=decide (j=endAt (size w)) := by
  rw [tail _ _ (by unfold record at e;omega),Ribbon.upper _ _ e]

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

theorem budget (w : Word) :
    code.left.bits.length=143 ∧ code.right.bits.length=1 ∧
      code.start w=9 ∧ (code.data w).length=4647+1606*w.length := by
  refine ⟨by change Rounds.left.bits.length=143;simp only [Rounds.left,List.length_ofFn],rfl,rfl,?_⟩
  simp only [code,List.length_ofFn,(geometry _).2,size]
  omega

theorem intact {w : Word} (e : Clean (layout w)) : board w=Ribbon.board w := by
  funext j
  by_cases l : j<capAt (size w)
  · rw [board,if_pos l,Ribbon.board,if_pos l,patternAt,Ribbon.patternAt]
    have g : ∀ k,data w k=normal := e
    rw [g,normal,clean,Relay.ordinary]
  exact tail _ _ (by omega)

theorem selected (w : Word) (i : Nat) (v : i≤size w)
    (h : ∀ k<i, data w k=normal) :
    Cell (board w) (anchor i) (odd i) (data w i).1 (data w i).2 := by
  intro j l
  have u := interval (size w)
  have r := (interval i).1
  have g : j<capAt (size w) := by omega
  by_cases e : j<anchor i
  · rw [patch,if_neg (by omega),if_neg (by omega),if_neg (by omega),background]
    by_cases z : j<9
    · exact lower _ _ z
    rw [board,if_pos g,patternAt,h _ (by omega),normal,clean,background]
  rw [board,if_pos g,patternAt,show (j-9).toNat/143=i by omega]

theorem ready (w : Word) : Armed (board w) (site 0) :=
  (selected w 0 (Nat.zero_le _) (fun _ l => by omega)).armed

variable {w : Word} {k : Nat}

theorem called (e : Fault (layout w) k) :
    Cell (board w) (anchor k) (odd k) (data w k).1 (data w k).2 :=
  selected _ _ (by have := Ribbon.width w;have := e.inside;unfold size;omega) e.2

theorem fired (e : Fault (layout w) k) :
    first (board w) (40+286*k) := (called e).report (Ribbon.discrepancy e)

theorem sent (e : Fault (layout w) k) :
    Cut.PulseAt (run (board w) (Relay.listen k)) 9 false :=
  (called e).arrive (Ribbon.discrepancy e)

theorem silent (e : Clean (layout w)) : ¬rings (board w) := by
  rw [intact e]
  exact Ribbon.silent e

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Panel
