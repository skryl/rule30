import Rule30.CompassBellCrestScopePulse

/-!
Keep the whole Ribbon board through its archive. An alternating
right exterior begins immediately after the last archive bit.
The patch is shorter and its two tails are fixed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Scope
open Pulse (Word)
open Relay (capAt anchor interval Cell)
open Ribbon (record size layout data Clean Fault)
open Queue.Flare
open Center.Reverse (word)

def stop (n : Nat) := 703+287*n

theorem geometry (w : Word) :
    capAt (size w)=695+286*↑w.length ∧ record w=703+286*↑w.length ∧
    ↑(stop w.length)=record w+↑w.length := by
  unfold record stop size
  have := (interval (w.length+2)).2
  omega

def right : Period := ⟨[true,false],by decide⟩

def code : Encoding where
  left := Rounds.left
  right := right
  start := fun _ => 9
  data w := List.ofFn fun i : Fin (stop w.length-9) => Ribbon.board w (9+↑i.val)

def board (w : Word) := code.row w

theorem budget (w : Word) :
    code.left.bits.length=143 ∧ code.right.bits.length=2 ∧
    code.start w=9 ∧ (code.data w).length=694+287*w.length := by
  refine ⟨by change Rounds.left.bits.length=143;simp only [Rounds.left,List.length_ofFn],rfl,rfl,?_⟩
  simp only [code,List.length_ofFn,stop]
  omega

theorem agrees (w : Word) (j : Int) (l : j<↑(stop w.length)) :
    board w j=Ribbon.board w j := by
  rw [board,Encoding.row]
  dsimp only [code]
  split
  · rw [Ribbon.lower _ _ (by omega)]
    simp only [Rounds.left,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    exact same (by omega)
  rw [dif_pos (by rw [List.length_ofFn];omega)]
  simp only [List.get_eq_getElem,List.getElem_ofFn,show 9+↑(j-9).toNat=j by omega]

theorem suffix (w : Word) : Alt (board w) (stop w.length) := by
  have u : 9≤stop w.length := by unfold stop;omega
  have eq (j : Int) (h : ↑(stop w.length)≤j) :
      board w j=right.read (j-↑(stop w.length)).toNat := by
    rw [board,Encoding.row]
    dsimp only [code]
    rw [if_neg (by omega),dif_neg (by rw [List.length_ofFn];omega),List.length_ofFn,
      show (j-9).toNat-(stop w.length-9)=(j-↑(stop w.length)).toNat by omega]
  have r (k : Nat) : right.read k=decide (k%2=0) := by
    have e : ∀ i : Fin 2,[true,false].get i=decide (i.val=0) := by decide
    exact e ⟨k%2,by omega⟩
  intro j l
  rw [eq j l,eq _ (by omega),r,r]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
  omega

theorem selected {w : Word} {i : Nat} (f : Fault (layout w) i) :
    Cell (board w) (anchor i) (data w i).1 (data w i).2 := by
  have u := f.inside
  have v := Ribbon.width w
  have z := geometry w
  have g := (interval i).1
  intro j l
  rw [agrees _ _ (by omega)]
  exact Ribbon.called f _ l

theorem capBits (w : Word) : word (board w) (capAt (size w)) 8=176 := by
  have z := geometry w
  let r := capAt (size w)
  have e (d : Int) (lo : 0≤d) (hi : d<8) :
      board w (r+d)=(176:Nat).testBit d.toNat := by
    unfold r
    rw [agrees _ _ (by omega),Ribbon.board,if_neg (by omega),if_pos (by omega),
      show capAt (size w)+d-capAt (size w)=d by omega]
  have g := sameWord (x:=board w) (j:=r) (y:=fun j => (176:Nat).testBit j.toNat)
    (i:=0) (n:=8) (by intro k l;rw [Int.zero_add];exact e _ (by omega) (by omega))
  exact g.trans (by decide)

theorem shielded {w : Word} (h : Clean (layout w)) :
    Socket (board w) (9+22*size w) ∧ board w (terminal (9+22*size w))=true := by
  have z := geometry w
  have a := Ribbon.shielded w h
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j l
    change j<capAt (size w) at l
    rw [agrees _ _ (by omega)]
    exact a.1.1 _ l
  · rw [←Center.Reverse.crop]
    change word (board w) (capAt (size w)) 8%128=48
    rw [capBits]
  change board w (capAt (size w)+7)=true
  rw [agrees _ _ (by omega)]
  exact a.2

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Scope
