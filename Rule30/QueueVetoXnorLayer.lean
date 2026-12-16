import Rule30.TrackChimeVaneLink

/-! Two independently chosen literal digits. A single surviving
payload is selected on different residues over successive sweeps. -/
namespace Rule30.QueueVeto.Xnor
open Rule30.DoubleRelay.Bobbin
open Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
open TrackChime
open TrackChime.Vane (P length)
open Weave (Machine)
set_option Elab.async false
set_option maxRecDepth 3500
set_option maxHeartbeats 1600000

def one (n k : Nat) := Z k ++ true :: Z (n-k-1)
def layer (n k : Nat) := Z (k+1) ++ P ++ Z (n-k-6)
def pairWord (n a b : Nat) (u v : Bool) := Z a ++ u :: (Z (b-a-1) ++ v :: Z (n-b-1))

variable {n k a b : Nat}

theorem one_at (e : k<n) (i : Nat) :
    (one n k)[i]?=if i<n then some (decide (i=k)) else none := by
  simp only [one,List.getElem?_append,Z,List.length_replicate,List.getElem?_replicate,
    List.getElem?_cons]
  repeat' first | rfl | omega | split | rw [decide_eq_true (by omega)] | rw [decide_eq_false (by omega)]

theorem size (e : k+6≤n) : (layer n k).length=n := by
  simp only [layer,List.length_append,Z_length,show P.length=5 by decide]
  omega

theorem atLayer (e : k+6≤n) (i : Nat) :
    (layer n k)[i]?=if i<n then some (decide (i=k+2 ∨ i=k+5)) else none := by
  simp only [layer,List.getElem?_append,Z,List.length_append,List.length_replicate,
    List.getElem?_replicate,show P.length=5 by decide]
  have h (j : Nat) (u : j<5) : P[j]?=some (decide (j=1 ∨ j=4)) :=
    (by decide : ∀ t : Fin 5,P[t.val]?=some (decide (t.val=1 ∨ t.val=4))) ⟨j,u⟩
  split
  · split
    · rw [if_pos (by omega),decide_eq_false (by omega)]
    · rw [h _ (by omega),if_pos (by omega)]
      simp only [show (i-(k+1)=1) ↔ i=k+2 by omega,
        show (i-(k+1)=4) ↔ i=k+5 by omega]
  repeat' first | rfl | omega | split | rw [decide_eq_false (by omega)]

theorem pair_size (h : a<b) (e : b<n) (u v : Bool) : (pairWord n a b u v).length=n := by
  simp only [pairWord,List.length_append,List.length_cons,Z_length]
  omega

theorem pair_at (h : a<b) (e : b<n) (u v : Bool) (i : Nat) :
    (pairWord n a b u v)[i]?=if i<n then some (if i=a then u else if i=b then v else false)
      else none := by
  simp only [pairWord,List.getElem?_append,Z,List.length_replicate,
    List.getElem?_replicate,List.getElem?_cons]
  repeat' first | rfl | omega | split

theorem emitted (e : k<n) :
    [false] ++ (one n k).flatMap (emit (P++[false]))=layer (n+6) k := by
  rw [one,layer,Z,Z,List.flatMap_append,List.flatMap_cons,emit_zeros,emit_zeros]
  change [false] ++ (Z k ++ ((P++[false]) ++ Z (n-k-1)))=_
  rw [show Z (n+6-k-6)=Z 1 ++ Z (n-k-1) by rw [←Z_add];congr 1;omega,
    show Z (k+1)=Z 1 ++ Z k by rw [←Z_add,Nat.add_comm]]
  simp [List.append_assoc,Z]

end Rule30.QueueVeto.Xnor
