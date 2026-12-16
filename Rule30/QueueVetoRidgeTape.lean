import Rule30.QueueVetoRidgeClock

/-! The generated pair selects which of two adjacent ranks
will carry each payload symbol. All symbols are treated uniformly. -/
namespace Rule30.QueueVeto.Ridge
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Race (answer due)

def extra (a b : Bool) := (a && b).toNat
def carry (a b : Bool) : Word := if a && b then [true] else []
def slot (a b : Bool) (j : Nat) := 900+(extra a b+2*j)

theorem pairAt {j : Nat} {v : Bool} {w : Word} (h : w[j]?=some v) :
    (balanced w)[2*j]?=some v := by
  induction w generalizing j with
  | nil => simp at h
  | cons c w ih =>
    cases j with
    | zero => simpa [balanced] using h
    | succ j =>
      rw [List.getElem?_cons_succ] at h
      rw [balanced,show 2*(j+1)=2*j+1+1 by omega,List.getElem?_cons_succ,
        List.getElem?_cons_succ,ih h]

theorem appAt {j : Nat} {v : Bool} {w : Word} (h : (code w)[j]?=some v) :
    (app w)[896+2*j]?=some v := by
  rw [app,List.getElem?_append_right (by rw [List.length_replicate];omega),
    List.length_replicate,Nat.add_sub_cancel_left,pairAt h]

variable (a b : Bool) (w : Word)

theorem extraBound : extra a b≤1 := by cases a <;> cases b <;> decide

theorem size : (carry a b).length=extra a b := by cases a <;> cases b <;> rfl

theorem third (l : answer a b=false) : tape a b w 3=true::carry a b :=
  by cases a <;> cases b <;> first | rfl | contradiction

theorem fourth (l : answer a b=false) : tape a b w 4=carry a b++app w :=
  Veil.update (program a b w) [true] 3 true (carry a b) (third a b w l)

theorem emitted (l : answer a b=false) :
    Needle.write (program a b w) (scene a b w) 3 (stamp a b w 3)=app w := by
  rw [writes _ _ _ _ (live _ _ _ l _),third _ _ _ l]
  rfl

theorem length (l : answer a b=false) :
    (stamp a b w 4).extent=902+extra a b+4*w.length := by
  rw [appointment _ _ _ _ (fun i _ => live a b w l i),Needle.book,fourth _ _ _ l]
  dsimp only
  rw [List.length_append,size,appLength]
  omega

theorem present {j : Nat} {v : Bool} (h : (code w)[j]?=some v) :
    (install a b w).raw ((install a b w).rank (slot a b j))=v :=
  maskAt a b h (extraBound a b)

theorem queued {j : Nat} {v : Bool} (h : (code w)[j]?=some v) (l : answer a b=false) :
    (tape a b w (slot a b j)).head?=some v := by
  have f := appAt h
  have g : 896+2*j<(app w).length := (List.getElem?_eq_some_iff.mp f).choose
  have p := Veil.back (program a b w) [true] 3 true (carry a b) (third _ _ _ l) _ g
  have e : (app w)[896+2*j]=v := by
    rw [List.getElem?_eq_getElem g] at f
    exact Option.some.inj f
  rw [slot,show 900+(extra a b+2*j)=3+(true::carry a b).length+(896+2*j)
    by rw [List.length_cons,size];omega]
  exact p.trans (congrArg some e)

theorem inExtent {j : Nat} {v : Bool} (h : (code w)[j]?=some v) (l : answer a b=false) :
    slot a b j<(stamp a b w 4).extent := by
  have g : j<(code w).length := (List.getElem?_eq_some_iff.mp h).choose
  rw [codeLength] at g
  rw [length _ _ _ l,slot]
  omega

end Rule30.QueueVeto.Ridge
