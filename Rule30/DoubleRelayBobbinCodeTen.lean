import Rule30.DoubleRelayBobbinCodeRotate

/-! Ten cyclic appendants. A high at even position 2r encodes r.
A high at odd position 2r+1 encodes r+2,r+3. Rule 8 groups two
residues into one child and rule 5 writes three singleton children.
Uniform bit spacing gives the converse reduction on all Bobbin tapes. -/
namespace Rule30.DoubleRelay.Bobbin.Code.Ten
open ForwardLoom.Bobbin.Fifo
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 10000000

def marks (n : Nat) (a : List Nat) : Word := (List.range n).map fun j => a.contains j

def table : CTS.Program := ⟨10,by decide,fun i =>
  [marks 10 [0],marks 12 [2],marks 10 [4],marks 12 [6,8],marks 10 [2],
   marks 20 [4,6,10],marks 2 [],marks 10 [0,4],marks 10 [1],marks 20 [4,12]][i.val]!⟩

def key : Key table := fun i =>
  [[0],[2,3],[1],[3,4],[2],[4,0],[3],[0,1],[4],[1,2]][i.val]!

theorem checked : Pattern key 2 := by
  constructor
  · rfl
  · change ∀i : Fin 10,key i≠[]
    decide +kernel
  · change ∀i : Fin 10,∀q : Digit,key (shift i (2*q.val))=rot q (key i)
    decide +kernel
  · change ∀i : Fin 10,shift (origin table) (table.rules i).length=place table 2 (send 0 (key i)).write
    decide +kernel
  change ∀i : Fin 10,(send 0 (key i)).ones=encode key (origin table) (table.rules i)
  decide +kernel

def rearPhase (w : Word) := phase (w.length/2)
def relay (w : Word) := compile key (CTS.initial table w) (rearPhase w)

theorem alignment (w : Word) (h : w.length%2=0) :
    aligned table 2 (rear (CTS.initial table w)) (rearPhase w) := by
  change shift (origin table) w.length=place table 2 (phase (w.length/2))
  rw [←placeAt checked.size,show 2*(w.length/2)=w.length by omega]

theorem toBobbin (w : Word) (h : w.length%2=0) :
    Halts CTS.next CTS.halted (CTS.initial table w) ↔
      Halts CTS.next CTS.halted (CTS.initial ForwardLoom.Bobbin.source (relay w)) :=
  equivalent (valid checked) (alignment w h)

theorem fromBobbin (w : Word) :
    Halts CTS.next CTS.halted (CTS.initial table (spread 2 w)) ↔
      Halts CTS.next CTS.halted (CTS.initial ForwardLoom.Bobbin.source w) :=
  reverse checked rfl w

theorem transmits (w : Word) (h : w.length%2=0) (n : Nat) :
    ∃t,delay key (CTS.initial table w) (rearPhase w)≤t ∧
      Holds key (aligned table 2) (iterateSource CTS.next (CTS.initial table w) n)
        (read (relay w) t) := atCommand (valid checked) (alignment w h) n

theorem size (w : Word) : (relay w).length≤50*w.length+21 := by
  have l (i : Position table) (w : Word) :
      (encode key i w).length≤2*w.length := by
    induction w generalizing i with
    | nil => simp [encode]
    | cons b w ih =>
      have a : (key i).length≤2 := (by decide : ∀z : Fin 10,(key z).length≤2) _
      have d := ih (shift i 1)
      rw [encode,List.length_append,List.length_cons]
      cases b <;> simp <;> omega
  exact Nat.le_trans (costBound _ _ _) (by
    have g := l (CTS.initial table w).phase w
    change 25*(encode key (CTS.initial table w).phase w).length+21≤_
    omega)

theorem merged (q : Digit) :
    (send q (key (8 : Fin 10))).ones=[q+2,q+3] ∧
    encode key (place table 2 q) (table.rules (8 : Fin 10))=[q+2,q+3] ∧
    (table.rules (8 : Fin 10)).count true=1 := by decide +revert +kernel

theorem splitThree (q : Digit) :
    (send q (key (5 : Fin 10))).ones=[q+2,q+3,q] ∧
    encode key (place table 2 q) (table.rules (5 : Fin 10))=[q+2,q+3,q] ∧
    (table.rules (5 : Fin 10)).count true=3 := by decide +revert +kernel

end Rule30.DoubleRelay.Bobbin.Code.Ten
