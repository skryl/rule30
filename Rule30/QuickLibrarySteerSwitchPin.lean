import Rule30.QuickLibrarySteerSwitchReceiver

namespace Rule30.Quick.Seven.Library.Steer.Switch
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 9000
open Duet (Send First flight)

/-! A single cell can supply an independent input to AND
or OR, or load a fresh value. The complete later command list
is retained under a diagnostic edit at the instruction tick. -/

inductive Gate where
  | conj | disj | load
  deriving DecidableEq, Repr

def Gate.op : Gate → Bool → Op
  | .conj,b => if b then .keep else .clear
  | .disj,b => if b then .set else .keep
  | .load,b => if b then .set else .erase
def Gate.key : Gate → Nat
  | .conj => 3
  | .disj => 6
  | .load => 1
def Gate.raw : Gate → Bool → Bool
  | .load,b => !b
  | _,b => b
def Gate.value : Gate → Bool → Bool → Bool
  | .conj,s,b => s && b
  | .disj,s,b => s || b
  | .load,_,b => b

def site (g : Gate) (j : Int) := j-9+↑g.key
def setPin (x : Row) (j : Int) (g : Gate) (b : Bool) : Row := fun i =>
  if i=site g j then g.raw b else x i

theorem pin (g : Gate) (b c s : Bool) :
    (g.op b).act s=g.value s b ∧ g.key<7 ∧
    (g.op b).word.testBit g.key=g.raw b ∧
    ∀k : Fin 7,k.val≠g.key → (g.op b).word.testBit k.val=(g.op c).word.testBit k.val := by
  cases g <;> cases b <;> cases c <;> cases s <;> decide +kernel

theorem rewrite (g : Gate) (b c : Bool) (j i : Int) (e : i≠site g j) :
    stencil j (g.op b) i=stencil j (g.op c) i := by
  rw [stencil,stencil]
  split
  · unfold site at e
    exact (pin g b c false).2.2.2 ⟨(i-(j-9)).toNat,by omega⟩ (by change (i-(j-9)).toNat ≠ g.key;omega)
  rfl

variable {x : Row} {j : Int} {s b : Bool} {v : List Op} {g : Gate}

theorem Ready.pin (h : Ready x j (g.op b::v) s) : x (site g j)=g.raw b := by
  have p := Switch.pin g b b s
  rw [site,←h.instruction _ p.2.1,p.2.2.1]

theorem Ready.change (h : Ready x j (g.op b::v) s) (c : Bool) :
    Ready (setPin x j g c) j (g.op c::v) s := by
  have a := Switch.pin g c b s
  constructor
  · intro i l
    rw [setPin,deck,splice]
    by_cases e : i=site g j
    · subst i
      unfold site
      rw [if_pos rfl,if_neg (by omega),stencil,if_pos (by omega),
        show (j-9+↑g.key-(j-9)).toNat=g.key by omega,a.2.2.1]
    rw [if_neg e,h.west _ l,deck,splice,rewrite g b c j i e]
  intro i l
  rw [setPin,if_neg (by unfold site;omega),h.east _ l]

theorem Ready.gate (h : Ready x j (g.op b::v) s) (c : Bool) :
    Ready (run (setPin x j g c) 81) (j-30) v (g.value s c) := by
  rw [←(Switch.pin g c b s).1]
  exact (h.change c).next

end Rule30.Quick.Seven.Library.Steer.Switch
