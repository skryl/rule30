import Rule30.CompassQueueFlareFinalBit
import Rule30.CompassQueueFlareDrainEdit

/-!
A single raw operand is copied from the input. The block count
depends only on length. Comparison and output sites do not move.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FinalBit
open Bell.Crest.Scan.Relay (sampleTape parts)
set_option Elab.async false

def search (len : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if 2*size (n+1)=len then n+1 else search len n

def depth (w : Word) := search w.length w.length
def operand (w : Word) := (w[2*left (depth w) true+1]?).getD false

def slots (d : Nat) := rounds d-2
def panel (m : Nat) (v : Bool) :=
  Bell.Crest.Scan.Relay.tape false
    (List.ofFn fun j : Fin m => if j.val=0 then v else true) true

def physical (w : Word) := panel (slots (depth w)) (operand w)

def mount (e : Encoding) (f : Word → Word) : Encoding where
  left := e.left
  right := e.right
  start w := e.start (f w)
  data w := e.data (f w)

theorem installed (e : Encoding) (f : Word → Word) (w : Word) :
    (mount e f).row w=e.row (f w) := rfl

def code := mount Cut.Double.install physical

def board (d : Nat) (b : Bool) := code.row (input d b)
def cell (d : Nat) : Int := 22+286*↑(rounds d)

variable {d n : Nat}

theorem grows {i j : Nat} (h : i<j) : size i<size j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have a := growth j
    rw [size]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|l
    · rw [e];omega
    have := ih l;omega

theorem found (l : d≤n) : search (2*size d) n=d := by
  induction n with
  | zero => rw [show d=0 by omega];rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le l with e|e
    · rw [search,e,if_pos rfl]
    have := grows e
    rw [search,if_neg (by omega),ih (by omega)]

theorem depthAt (d : Nat) (b : Bool) : depth (input d b)=d := by
  rw [depth,length,found (by have := growth d;omega)]

theorem ordered (d : Nat) : left d true<left d false := by
  induction d with
  | zero => decide
  | succ d ih =>
    have a := sizes d true
    rw [left,left];omega

theorem atPair (a b j : Nat) (h : j≤a) :
    (tape a b)[2*j+1]?=some (decide (j=a)) := by
  induction a generalizing j with
  | zero => rw [show j=0 by omega];rfl
  | succ a ih =>
    have u : tape (a+1) b=true::false::tape a b := by rw [tape,pairs];rfl
    rw [u]
    cases j with
    | zero => rw [decide_eq_false (by omega : 0≠a+1)];rfl
    | succ j =>
      rw [show 2*(j+1)+1=2*j+1+1+1 by omega,List.getElem?_cons_succ,List.getElem?_cons_succ,
        ih _ (by omega)]
      simp

theorem copied (d : Nat) (b : Bool) : operand (input d b)=b := by
  rw [operand,depthAt,input]
  cases b with
  | false =>
    have l := ordered d
    rw [atPair _ _ _ (by omega),decide_eq_false (by omega : left d true≠left d false)]
    rfl
  | true => rw [atPair _ _ _ (Nat.le_refl _),decide_eq_true rfl];rfl

theorem selectedPanel (d : Nat) : panel (slots d) false=sampleTape (slots d) 1 := by
  have g := growth d
  rw [sampleTape,decide_eq_false (by decide : 1≠0),
    decide_eq_true (by unfold slots;omega : slots d+1≠1),panel,parts]
  congr 2
  funext j
  simp

theorem neutralPanel (m : Nat) : panel m true=sampleTape m (m+2) := by
  rw [sampleTape,decide_eq_false (by omega : m+2≠0),
    decide_eq_true (by omega : m+1≠m+2),panel,parts]
  congr 2
  funext j
  rw [decide_eq_true (by omega : j.val+1≠m+2)]
  simp

theorem row (d : Nat) (b : Bool) : board d b=Cut.Double.install.row (panel (slots d) b) := by
  rw [board,code,installed,physical,depthAt,copied]

theorem one (d : Nat) : board d false=Copy.flip (board d true) (cell d) := by
  rw [row,row,selectedPanel,neutralPanel,Cut.Double.singleCell _ _ (by omega)]
  have e : Cut.Double.slot (slots d) 1=cell d := by
    have := growth d
    unfold Cut.Double.slot Bell.Crest.Scan.Relay.anchor site slots cell
    rw [if_neg (by decide : (1:Nat)≠0)]
    omega
  rw [e]

theorem common (d : Nat) (j : Int) : board d false j≠board d true j ↔ j=cell d := by
  rw [one,Copy.flip]
  split <;> simp_all

theorem slotsAt (d : Nat) : slots d+1+1=rounds d := by
  have := growth d;unfold slots;omega

theorem budget (d : Nat) (b : Bool) :
    code.left.bits.length=143 ∧ code.right.bits.length=1 ∧
    code.start (input d b)=9 ∧ (code.data (input d b)).length=1435+3212*(rounds d-1) := by
  let w := panel (slots d) b
  have u : Bell.Crest.Scan.Relay.Form w := ⟨_,_,_,rfl⟩
  have e := Cut.Double.budget u
  have a : Bell.Crest.Scan.Relay.size w=rounds d-1 := by
    unfold w panel
    rw [Bell.Crest.Scan.Relay.scale,List.length_ofFn]
    have := slotsAt d
    omega
  rw [a] at e
  have r : physical (input d b)=w := by rw [physical,depthAt,copied]
  simp only [code,mount,r]
  exact e

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FinalBit
