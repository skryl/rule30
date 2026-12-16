import Rule30.PentaDifferenceEdit

/-! A computable finite patch taking the original tag input.
Only command offsets 7 and 23 are read from each 24-command
frame. Periods 26 and 984 are independent of input and length. -/
namespace Rule30.Penta.Slant.Difference
open HiddenTile
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def countFrames (w : Word) := (w.length-26)/24
def digit (w : Word) (i : Nat) := w[i]?.getD false
def parse (w : Word) := List.ofFn fun i : Fin (countFrames w) =>
  (digit w (24*i.val+7),digit w (24*i.val+23))

theorem parsed (s : Data) (i : Nat) (l : i<s.length) :
    (digit (sourceWord s) (24*i+7),digit (sourceWord s) (24*i+23))=s[i] := by
  induction s generalizing i with
  | nil => contradiction
  | cons p s ih =>
    rw [show sourceWord (p::s)=control p ++ sourceWord s by simp [sourceWord,records]]
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.length_cons] at l
      rw [List.getElem_cons_succ,←ih i (by omega)]
      unfold digit
      rw [List.getElem?_append_right (by rw [show (control p).length=24 by rfl];omega),
        List.getElem?_append_right (by rw [show (control p).length=24 by rfl];omega),
        show (control p).length=24 by rfl,show 24*(i+1)+7-24=24*i+7 by omega,
        show 24*(i+1)+23-24=24*i+23 by omega]

theorem parsedSource (s : Data) : parse (sourceWord s)=s := by
  apply List.ext_getElem
  · rw [parse,List.length_ofFn,countFrames,(size _).1];omega
  intro i _ h
  simp only [parse,List.getElem_ofFn]
  exact parsed s i h

def west : Period where
  bits := List.ofFn fun i : Fin 26 => lane false 0 (-1-↑i.val)
  positive := by simp only [List.length_ofFn];decide

def east : Period where
  bits := List.ofFn fun i : Fin 984 => base.testBit (i.val%492)
  positive := by simp only [List.length_ofFn];decide

def encode (s : Data) : Word :=
  List.ofFn fun i : Fin (984*s.length) => board s (90+↑i.val)

def code : Encoding where
  start := fun _ => 90
  left := west
  right := east
  data w := encode (parse w)

theorem western (s : Data) (i : Int) (l : i<90) :
    board s i=west.read (90-i-1).toNat := by
  simp only [west,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  rw [board,row,if_pos l,lane,lane]
  congr 2
  omega

set_option maxRecDepth 6000 in
theorem eastern (s : Data) (i : Int) (l : 90+984*↑s.length≤i) :
    board s i=east.read ((i-90).toNat-984*s.length) := by
  simp only [east,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  rw [board,row]
  rw [if_neg (by omega)]
  split
  · congr 1;omega
  rw [blank _ _ (by omega),show patch (false,false)=base by decide +kernel]
  congr 1
  omega

theorem encoded (s : Data) : code.row (sourceWord s)=board s := by
  funext i
  rw [Encoding.row]
  dsimp only [code,encode]
  rw [parsedSource]
  split
  · rename_i h
    exact (western _ _ h).symm
  simp only [List.length_ofFn]
  split
  · rw [List.get_eq_getElem,List.getElem_ofFn,show (90:Int)+↑(i-90).toNat=i by omega]
  exact (eastern _ _ (by omega)).symm

theorem coupled (s : Data) :
    let w := sourceWord s
    let z := code.row w
    (rings z ↔ drains w) ∧
    (Balance.detector.eventually z ↔ drains w) ∧
    ((∀ t,run z t (-7)=beat t) ↔ ¬drains w) ∧
    tape w w.length=writes s ++ finalWrite ∧
    (List.range s.length).flatMap (fun i =>
      Slant.read (run z 151) (gate i+151) positions)=writes s := by
  dsimp only
  rw [encoded]
  exact ⟨column s,alarm s,heartbeat s,sweepOne s,sweepRead s⟩

end Rule30.Penta.Slant.Difference
