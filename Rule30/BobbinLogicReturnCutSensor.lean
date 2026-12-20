import Rule30.BobbinLogicReturnCut
import Rule30.BobbinLogicReturnNormalCheck

/-! A packet that adds one at a selected pair of phase coordinates
and subtracts one at its neighbour. Every other pair passes unchanged.
Both incoming coordinates survive, so packets compose by addition. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Cut.Sensor
open Action (act rep)
open Normal (move)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

def basis : Tape := [1,3,1,1,1,1,3,3,3,3,3,3,0,0,0,3,0,0,3,3,0,0,0,1,1,1,1,0,1,0]

def spin (j : Digit) : Tape :=
  let k := if j=0 then 0 else if j=1 then 2 else j.val+5
  basis.drop k ++ basis.take k

def edge (j q : Digit) : Digit := if j=q then 1 else if j+1=q then 4 else 0

def test (j a q : Digit) : Bool :=
  let s := Exact.sendFast q (move a (spin j))
  s.write == q && (Exact.sendFast 0 s.ones).write == if a=0 then edge j q else 0

theorem table (j a q : Digit) : test j a q=true := by
  decide +revert +kernel

theorem value (j a q : Digit) :
    (send q (move a (spin j))).write=q ∧
    (send 0 (send q (move a (spin j))).ones).write=if a=0 then edge j q else 0 := by
  have t := table j a q
  simp only [test,Exact.sendFast.eq,Bool.and_eq_true,beq_iff_eq] at t
  exact t

def packet (i j : Digit) := Ages.Fold.spell 0 (move (0-i) (spin j))

theorem emits (i j a : Digit) :
    send a (packet i j)=⟨a,move (a-i) (spin j)⟩ := by
  have e : send 0 (packet i j)=⟨0,move (0-i) (spin j)⟩ := Ages.Fold.spells _ _
  rw [Ages.Fold.translate,Ages.Fold.root,Ages.Fold.image,e]
  change State.mk (a+0) (move a (move (0-i) (spin j)))=_
  rw [Normal.translate,show ∀a i : Digit,a+(0-i)=a-i by decide,
      show ∀a : Digit,a+0=a by decide]

theorem sense (i j a q z : Digit) :
    act (packet i j) [a,q,z]=[a,q,z+(if a=i then edge j q else 0)] := by
  obtain ⟨e,f⟩ := value j (a-i) q
  rw [act,emits,act,act,act]
  change a::(send q (move (a-i) (spin j))).write::
    [(send z (send q (move (a-i) (spin j))).ones).write]=_
  rw [Action.translate _ z,e,f]
  simp only [show ∀a i : Digit,a-i=0 ↔ a=i by decide]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Cut.Sensor
