import Rule30.QuickLibrarySteerRawGateMount

namespace Rule30.Quick.Seven.Library.Steer.RawGate
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 9000
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare (bit)
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin (Port Fits place)
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin.Passage (Verdict)
open Rule30.Rotor.Front.Pair.Compass.Queue
open Rule30.DoubleRelay.Bobbin.Track.Quiet.Dock (west)

/-! Two physical pins at each instruction. A diagnostic can
change either, both, or neither after sampling the frame. -/

structure Action where
  cmd : Cmd
  flipS : Bool
  flipD : Bool
  deriving Repr

def Action.effective (a : Action) : Cmd := ⟨a.cmd.op,a.cmd.d ^^ a.flipD⟩
def Action.act (a : Action) (s : Bool) := a.effective.run (s ^^ a.flipS)
def Action.issue (a : Action) (x : Row) (j : Int) : Row := fun i =>
  if i=j then x i ^^ a.flipS else if i=j-2 then x i ^^ a.flipD else x i

def actual : List Action → Bool → Bool
  | [],s => s
  | a::v,s => actual v (a.act s)

theorem updated (o : Op) (d e : Bool) (k : Nat) (l : k<10) :
    (block o (d ^^ e)).testBit k=
      if k=8 then (block o d).testBit k ^^ e else (block o d).testBit k := by
  obtain ⟨p,_,r,w,_⟩ := data o false d
  by_cases h : k=8
  · subst k
    obtain ⟨f,_,q,_⟩ := data o false (d ^^ e)
    rw [if_pos rfl,←p ⟨8,by decide⟩,←f ⟨8,by decide⟩,q,r]
  rw [if_neg h]
  cases e
  · simp
  simp only [Bool.xor_true]
  exact (w ⟨k,l⟩ h).symm

variable {x : Row} {j : Int} {s : Bool} {v : List Cmd}

theorem Action.board (a : Action) (h : Board x j (a.cmd::v) s) :
    Board (a.issue x j) j (a.effective::v) (s ^^ a.flipS) := by
  constructor
  · intro i l
    rw [issue,if_neg (by omega),h.lower i l,instruction,instruction]
    by_cases k : i<j-10
    · rw [if_pos k,if_pos k,if_neg (by omega)];rfl
    rw [if_neg k,if_neg k,effective]
    dsimp only
    rw [updated _ _ _ _ (by omega)]
    by_cases b : i=j-2
    · rw [if_pos b,if_pos (by omega)]
    rw [if_neg b,if_neg (by omega)]
  rw [issue,if_pos rfl,h.bit]

theorem Action.bounded (a : Action) (x : Row) (j i : Int) (l : j<i) :
    a.issue x j i=x i := by rw [issue,if_neg (by omega),if_neg (by omega)]

def movie : List Action → Row → Int → Nat → Bool
  | [],x,_,t => run x t 2
  | a::u,x,j,t =>
    let z := a.issue x j
    if t<6 then run z t 2 else movie u (run z 6) (j-4) (t-6)

def record (x : Row) (t : Nat) (j : Int) (v : List Action) (u : Nat) :=
  if u<t then run x u 2 else movie v (run x t) j (u-t)

theorem walk {t : Nat} {v : List Action}
    (h : Board (run x t) j (v.map Action.cmd) s) :
    Port (run x (finish t v.length)) (j-4*↑v.length) := by
  have e := h.output.1
  simp only [List.length_map,←run_add] at e
  exact e

end Rule30.Quick.Seven.Library.Steer.RawGate
