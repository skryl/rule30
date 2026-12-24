import Rule30.QueueDialSieveResult

/-! Three high cells on blanks. The first high is the observer's
anchor. The last two form a pair. Both endpoints can be identified
locally, including when the three high cells are consecutive. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Anchor
open Pulse (Word)
open Gong (release)
open Ruler (frame)
open Ripple (Stream Light)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def span (w : Word) := body w+2

def patch (w : Word) (i : Int) := decide (i=0 ∨ i=↑(span w)-1 ∨ i=↑(span w))

def code : Encoding where
  left := Beacon.blank
  right := Beacon.blank
  start _ := 0
  data w := List.ofFn fun i : Fin (span w+1) => patch w i.val

theorem encoded (w : Word) (i : Int) : code.row w i=patch w i := by
  have h : 2≤span w := by unfold span;omega
  rw [Encoding.row]
  dsimp only [code]
  split
  · next g =>
    simp [Beacon.blank,Period.read,patch,show i≠0 by omega,show i≠↑(span w)-1 by omega,
      show i≠↑(span w) by omega]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn];congr 1;omega
  next g =>
    rw [List.length_ofFn] at g
    simp [Beacon.blank,Period.read,patch,show i≠0 by omega,show i≠↑(span w)-1 by omega,
      show i≠↑(span w) by omega]

def move (x : Row) (j : Int) : Row := fun i => x (i-j)

def left (x : Row) (i : Int) :=
  x i=true ∧ x (i-1)=false ∧ (x (i+1)=false ∨ x (i+2)=true)

def right (x : Row) (i : Int) :=
  x i=true ∧ x (i-1)=true ∧ x (i+1)=false

variable (w : Word) (j : Int)

theorem length : span w=2 ∨ 6≤span w := by
  cases w with
  | nil => exact .inl rfl
  | cons b w => rw [span,body];omega

theorem west (i : Int) : left (move (code.row w) j) i ↔ i=j := by
  have := length w
  simp only [left,move,encoded,patch,decide_eq_true_eq,decide_eq_false_iff_not]
  omega

theorem east (i : Int) : right (move (code.row w) j) i ↔ i=j+↑(span w) := by
  have := length w
  simp only [right,move,encoded,patch,decide_eq_true_eq,decide_eq_false_iff_not]
  omega

theorem distinct {v : Word} {k : Int}
    (h : move (code.row w) j=move (code.row v) k) : j=k ∧ w=v := by
  have l := (west w j _).mpr rfl
  have r := (east w j _).mpr rfl
  rw [h,west] at l
  rw [h,east] at r
  have f : body w=body v := by unfold span at r;omega
  exact ⟨l,Pin.injective (by rw [Pin.seed,Pin.seed,f])⟩

def localRow (x : Row) (i : Int) : Row := fun d => x (d+i)
def seed := localRow (code.row w) (span w)

theorem aligned : localRow (move (code.row w) j) (j+↑(span w))=seed w := by
  funext i
  rw [localRow,move,seed,localRow,show i+(j+↑(span w))-j=i+↑(span w) by omega]

theorem raw (i : Int) :
    seed w i=decide (i= -↑(span w) ∨ i= -1 ∨ i=0) := by
  rw [seed,localRow,encoded,patch]
  exact decide_eq_decide.mpr (by omega)

theorem seen (x : Row) (r : Int) (t : Nat) (i : Int) :
    run (localRow x r) t i=run x t (i+r) := Beacon.translated x r t i

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Anchor
