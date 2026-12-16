import Rule30.MovingReelBeadCausal

/-!
Compare a physically modified write with the corresponding source
write. All digits other than the new one stay fixed in the next
Bobbin FIFO. The physical comparison position is unchanged.
-/
namespace Rule30.MovingReel.Bead
open ForwardLoom.Bobbin.Fifo
open ForwardLoom.Bobbin.Fifo.Depth (tree digits)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select (clock spin)
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (detector)

def front (i j : Nat) := if j=0 then beforeRead i
  else digits (tree i)++digits (lead (j-1))
def rear (j : Nat) := if j=0 then [] else digits (cap (j-1))
def written (j : Nat) (v : Bool) := if j=0 then endDigit v else datum (!v)
def outgoing (i j : Nat) (v : Bool) :=
  State.mk 0 (front i j++written j v::rear j)

theorem produces (i j : Nat) (v : Bool) :
    turn (current i j v)=outgoing i j v := by
  cases j with
  | zero =>
    rw [finalPass,outgoing,front,rear,written,if_pos rfl,beforeRead,List.append_assoc]
    rfl
  | succ j =>
    rw [current,step,outgoing,front,rear,written,if_neg (by omega),
      Nat.add_sub_cancel,List.append_assoc]
    rfl

theorem distinct (j : Nat) (v : Bool) : written j v≠written j (!v) := by
  cases j with
  | zero => cases v <;> decide
  | succ j => cases v <;> simp [written] <;> decide

theorem single (i j : Nat) (v : Bool) : outgoing i j v≠outgoing i j (!v) := by
  intro e
  exact distinct j v (List.cons.inj (List.append_cancel_left (State.mk.inj e).2)).1

variable {i j n d : Nat} {b : Bool} {s : Row}

theorem popResult (a : n≤i) (g : n≤j) (b : Bool) :
    queue i j b (n+1)=outgoing (i-n) (j-n) (spin b n) := by
  have p := reached a g b
  rw [queue,ForwardLoom.Bobbin.Fifo.exact] at p ⊢
  rw [←Nat.add_assoc,turns,p,produces]

theorem corresponds (a : n≤i) (g : n≤j) (l : d≤25)
    (p : ∀k<point j n d,s k=run (seed i j b) (age n d) k) :
    detector.eventually s ↔ drains (outgoing (i-n) (j-n) (s (point j n d))) := by
  rw [(cutAt a g l p).1,←produces,
    ←show turns (current (i-n) (j-n) (s (point j n d))) 1=
      turn (current (i-n) (j-n) (s (point j n d))) by rfl,
    ←Depth.drop,route]
  exact and_congr (by omega) Iff.rfl

theorem transfer (h : j≤i) (g : n≤j) (l : d≤25) (b : Bool) :
    let z := run (seed i j b) (age n d)
    let v := z (point j n d)
    queue i j b (n+1)=outgoing (i-n) (j-n) v ∧
    (detector.eventually z ↔ drains (queue i j b (n+1))) := by
  have a := Nat.le_trans g h
  have k := corresponds a g l (s:=run (seed i j b) (age n d)) (b:=b) (fun _ _=>rfl)
  dsimp only
  rw [popResult a g,heldAt h g l]
  rw [heldAt h g l] at k
  exact ⟨rfl,k⟩

end Rule30.MovingReel.Bead
