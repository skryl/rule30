import Rule30.LampRelayRun

/-!
Eleven ticks before the stations start, the far western rail has
five ones per block of seven. This preimage is absent from the
eventual four-phase western cycle of a running station.
-/
namespace Rule30.Quick.LampRelay

open Seven.Jump (time)
open Decade (Pair pairs push rewind pull)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000

namespace Preimage

/-- Thirty-five sites suffice for these eleven particular rewinds.
The last seven repeat to the west. -/
def mask : Nat → Nat
  | 0 => 0x77efdfbf7
  | 1 => 0x193264c99
  | 2 => 0x0e1c3870e
  | 3 => 0x040810204
  | 4 => 0x77efdfbf7
  | 5 => 0x193264c99
  | 6 => 0x0e1c3870d
  | 7 => 0x040810206
  | 8 => 0x77efdfc03
  | 9 => 0x1932527fc
  | 10 => 0x0e1b5c248
  | _ => 0x73d167b6f

def index (j : Nat) := if j<28 then j else 28+j%7
def bit (k j : Nat) := (mask k).testBit (index j)
def cell (k j : Nat) : Pair :=
  (bit k j, if j=0 then (control (21-k)).2 else bit k (j-1))

private theorem checks : ∀ k : Fin 11,
    control (20-k.val)=cell (k.val+1) 0 ∧
    ∀ j : Fin 36, push (bit k.val j.val) (cell (k.val+1) j.val)=
      cell (k.val+1) (j.val+1) := by decide +kernel

private theorem step (k : Nat) (l : k<11) (j : Nat) :
    push (bit k j) (cell (k+1) j)=cell (k+1) (j+1) := by
  let u := if j<29 then j else 29+(j-29)%7
  have h := (checks ⟨k,l⟩).2 ⟨u,by unfold u;split <;> omega⟩
  have m : (u=0)=(j=0) := propext (by unfold u;split <;> omega)
  have i : index u=index j := by unfold index u;repeat' first | omega | split
  have a : index (u-1)=index (j-1) := by unfold index u;repeat' first | omega | split
  have b : index (u+1)=index (j+1) := by unfold index u;repeat' first | omega | split
  simp only [cell,bit,show ∀ n : Nat, n+1≠0 by omega,if_false,
    Nat.add_sub_cancel,m,i,a,b] at h ⊢
  exact h

private theorem back (k : Nat) (l : k<11) :
    pull (bit k) (control (20-k))=bit (k+1) := by
  have e (j : Nat) : pairs (bit k) (control (20-k)) j=cell (k+1) j := by
    induction j with
    | zero => exact (checks ⟨k,l⟩).1
    | succ j ih => rw [pairs,ih,step _ l]
  funext j
  exact congrArg Prod.fst (e j)

private theorem start : rail=bit 0 := by
  funext j
  have h : ∀ i : Fin 35, wall 0 (13+i.val)=bit 0 i.val := by decide +kernel
  rw [common true]
  change wall 0 (13+j)=_
  by_cases l : j<28
  · exact h ⟨j,by omega⟩
  have e := h ⟨28+j%7,by omega⟩
  simp only [wall,bit] at e ⊢
  rw [show slot (13+(28+j%7))=slot (13+j) by unfold slot;split <;> split <;> omega,
    show index (28+j%7)=index j by unfold index;repeat' first | omega | split] at e
  exact e

theorem trace (k : Nat) (l : k≤11) : rewind rail control (21-k) k=bit k := by
  induction k with
  | zero => exact start
  | succ k ih =>
    rw [rewind,show 21-(k+1)+1=21-k by omega,ih (by omega),
      show 21-(k+1)=20-k by omega,back _ (by omega)]

theorem western (n : Nat) (g : Fin 16) (a b : Bool) (u j : Nat) (l : 28≤j) :
    run (initial n g a b u) (time n+10) (-↑j)=(0x73:Nat).testBit (j%7) := by
  have h := (accepts (data n g a b u)).run rail 10 (by decide)
  rw [run_add,arrives,h,Decade.west,show 21-10=11 by decide,
    show 10=21-11 by decide,trace 11 (by decide),bit,index,if_neg (by omega)]
  exact (show ∀ i : Fin 7, (mask 11).testBit (28+i.val)=(0x73:Nat).testBit i.val
    by decide +kernel) ⟨j%7,by omega⟩

end Preimage

end Rule30.Quick.LampRelay
