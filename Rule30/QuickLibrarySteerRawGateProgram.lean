import Rule30.QuickLibrarySteerRawGateMovie

namespace Rule30.Quick.Seven.Library.Steer.RawGate
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 400000
set_option exponentiation.threshold 2048
set_option maxRecDepth 9000
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare (bit)
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin (Port Fits place)
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin.Passage (Verdict)
open Rule30.Rotor.Front.Pair.Compass.Queue
open Rule30.DoubleRelay.Bobbin.Track.Quiet.Dock (west)

/-! A literal two-input socket, arbitrary-length parity,
and a three-high example. All three use the same detector. -/

def input (s : Bool) : Row := fun i => if i=0 then s else false
def code (v : List Cmd) (s : Bool) := mount (input s) 0 0 v

theorem loadZero (v : List Cmd) (s : Bool) : Board (code v s) (start 0 v.length) v s :=
  beginAt (input s) 0 0 v

theorem sample (v : List Cmd) (s : Bool) (k : Int)
    (h : start 0 v.length<k) : code v s k=false := by
  have q := source (input s) 0 0 v 0 (k-start 0 v.length) (by omega)
  rw [Int.sub_zero,Int.sub_add_cancel] at q
  change code v s k=input s (k-start 0 v.length) at q
  rw [q,input,if_neg (by omega)]

theorem selector (o : Op) (v : List Cmd) (d d' : Bool) (j i : Int) (l : i<j)
    (r : i≠j-2) : layout j (⟨o,d'⟩::v) i=layout j (⟨o,d⟩::v) i := by
  simp only [instruction]
  split
  · rfl
  have k := updated o d (d ^^ d') (i-(j-10)).toNat (by omega)
  rwa [if_neg (by omega),show (d ^^ (d ^^ d'))=d' by cases d <;> cases d' <;> rfl] at k

theorem socket (o : Op) (v : List Cmd) (s d : Bool) :
    let j := start 0 (v.length+1)
    let x := code (⟨o,d⟩::v) s
    x j=s ∧ x (j-2)=d ∧
    run x 6 (j-4)=gate o s d ∧
    (∀s' d' i,i≠j → i≠j-2 → code (⟨o,d'⟩::v) s' i=x i) := by
  let j := start 0 (v.length+1)
  have h := loadZero (⟨o,d⟩::v) s
  refine ⟨h.bit,h.input,h.next.bit,?_⟩
  intro s' d' i l r
  have g := loadZero (⟨o,d'⟩::v) s'
  change i≠j at l
  change i≠j-2 at r
  by_cases p : i<j
  · exact (g.lower i p).trans ((selector o v d d' j i p r).trans (h.lower i p).symm)
  have u : j<i := by omega
  exact (sample (⟨o,d'⟩::v) s' i u).trans (sample (⟨o,d⟩::v) s i u).symm

def xor (b : Bool) : Cmd := ⟨6,b⟩
def parity : List Bool → Bool
  | [] => false
  | b::w => b ^^ parity w

theorem xorRun (w : List Bool) (s : Bool) :
    eval (w.map xor) s=(s ^^ parity w) := by
  induction w generalizing s with
  | nil => cases s <;> rfl
  | cons b w ih =>
    rw [List.map_cons,eval,ih,parity]
    cases b <;> cases s <;> cases parity w <;> rfl

theorem parityClock (x : Row) (t : Nat) (i : Int) (w : List Bool) :
    Verdict (fun u => run (mount x t i (w.map xor)) u 2) (run x t i ^^ parity w)
      (Flare.Pin.due (finish t w.length)) := by
  have h := clock x t i (w.map xor)
  rwa [xorRun,List.length_map] at h

def turn (b : Bool) : Action := ⟨⟨8,false⟩,false,b⟩

theorem triple (x : Row) (t : Nat) (i : Int) (b c : Bool) :
    Verdict (record (mount x t i [⟨8,false⟩,⟨8,false⟩]) t (start t 2) [turn b,turn c])
      (run x t i && b && c) (Flare.Pin.due (finish t 2)) := by
  have h := trace x t i [turn b,turn c]
  rw [show actual [turn b,turn c] (run x t i)=(run x t i && b && c) by
    cases run x t i <;> cases b <;> cases c <;> rfl] at h
  exact h

end Rule30.Quick.Seven.Library.Steer.RawGate
