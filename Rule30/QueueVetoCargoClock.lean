import Rule30.QueueVetoCargoBoard

/-! The installed clock reads the six literal program cells.
Changing the odd factor and mounting the western receiver keep
every tap through the final data position. -/
namespace Rule30.QueueVeto.Cargo
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)

variable (w : Word) (b : Bool)

theorem limit (n : Nat) : pin n≤0 := by
  rw [pin,Clock.tap,show ref.d=0 from rfl]
  omega

theorem header (i : Int) (l : 0≤i) : bare w b i=anchor i := by
  rw [bare,Copper.plug,Copper.upper _ _ _ _ i (Int.le_trans (limit _) l),
    initial,ref.fixed _ _ l]
  rfl

def boundary (n : Nat) := station n-41*↑(date n)

def sender : Clock where
  x := bare w b
  d := 0
  P := stride w b
  E := age 0 (input w b)
  B j := Copper.locate (bare w b) 0 (boundary w.length) (stride w b*2^j)
  H := fun i l => by
    rw [Ruler.same (header w b) _ _ l,header _ _ _ l]
    exact stable _ _ l
  L j := Copper.found (Copper.rewound (signal w b).1.1)
    (by have := limit w.length;unfold boundary station Copper.port;omega) (nonzero w b j)

theorem loaded : Queue.Binary.Loaded (sender w b) program := by
  have a : (List.ofFn fun i : Fin (Queue.Fast.raw program).length =>
      (34:Nat).testBit i.val)=Queue.Fast.raw program := by decide +kernel
  apply Eq.trans _ a
  unfold Queue.Binary.table
  apply congrArg List.ofFn
  funext i
  simp only [sender]
  rw [header w b _ (by omega),top]

theorem equalOrAbove (j : Nat) (l : j≤rank w.length) :
    pin w.length≤ref.tap j := by
  rcases Nat.eq_or_lt_of_le l with rfl|e
  · exact Int.le_refl _
  exact Int.le_of_lt (ref.decreasing e)

theorem tap (j : Nat) (l : j≤rank w.length) : (sender w b).tap j=ref.tap j := by
  have e : frame (initial w b) (stride w b*2^j)=
      ref.row (preload w b+2^j*factor w b) := by
    rw [ref.add,initial,stride,Nat.mul_assoc,Nat.mul_comm (factor w b)]
    rfl
  have h : Rightmost ((sender w b).row (2^j)) (sender w b).x (ref.tap j) := by
    have m := equalOrAbove w j l
    simp only [Clock.row,sender]
    constructor
    · rw [retain _ _ _ _ m,e,ref.stride,oddFactor,decide_eq_true (by decide),
        Bool.xor_true,bare,Copper.plug,Copper.upper _ _ _ _ _ m,initial]
      simp
    intro i hi
    rw [retain _ _ _ _ (by omega),e,ref.periodic _ _ _ _ hi,bare,Copper.plug,
      Copper.upper _ _ _ _ _ (by omega),initial]
  exact ((sender w b).change j).unique h

def current := state program (input w b)
def time := elapsed program (input w b)
def physical (i : Nat) := stride w b*time w b i

theorem reached : current w b (count w.length)=first (payload w b) :=
  generated ..

theorem priced : time w b (count w.length)=bill w b := by
  change age (count w.length) (current w b (count w.length)).tape-age 0 (input w b)=_
  rw [reached]
  rfl

theorem synchronized : physical w b (count w.length)=date w.length := by
  rw [physical,priced,common]

theorem readout :
    (sender w b).row (time w b (count w.length))=frame (bare w b) (date w.length) := by
  rw [Clock.row,←synchronized w b]
  simp only [sender,physical]

theorem terminal :
    (sender w b).row (time w b (count w.length))
      ((sender w b).tap (rank w.length))=b := by
  rw [tap _ _ _ (Nat.le_refl _),readout,←show pin w.length=ref.tap (rank w.length) from rfl,
    retain _ _ _ _ (Int.le_refl _),capture _ _ _ (Int.le_refl _),normalized]

end Rule30.QueueVeto.Cargo
