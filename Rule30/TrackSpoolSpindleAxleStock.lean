import Rule30.TrackSpoolSpindleAxle

/-!
Install a finite part list on top of an arbitrary infinite western
tape. Each finite prefix is a valid use of the existing strip compiler.
The padding passes keep the letter and align the period-12 carrier.
-/
namespace Rule30.TrackSpool.Spindle.Axle
open StripPlan (Part Bits)
open Plan.Packed (pack pack_bit pack_lt)
open Ruler (frame)
set_option maxHeartbeats 840000
set_option maxRecDepth 5000

def last (v : Bits) (n : Nat) : Part :=
  ⟨n,n,pack (fun i => v (n-1-i)) n,by omega,pack_lt _ _⟩
def stock (v : Bits) : List Part → Bits
  | [] => v
  | p::ps => StripPlan.before p (stock v ps)
def Loaded (x : Row) (j : Int) (ps : List Part) (v : Bits) :=
  ∀n, StripPlan.Ready x j (ps++[last v n])

theorem cell (v : Bits) (n i : Nat) (l : i<n) : StripPlan.bits [last v n] i=v i := by
  rw [StripPlan.bits,StripPlan.before,if_pos (show i<(last v n).width from l)]
  change (pack (fun j => v (n-1-j)) n).testBit (n-1-i)=_
  rw [pack_bit,decide_eq_true (by omega),Bool.true_and,show n-1-(n-1-i)=i by omega]

theorem readyAt (v : Bits) (ps : List Part) (n i : Nat)
    (l : i<StripPlan.width (ps++[last v n])) :
    stock v ps i=StripPlan.bits (ps++[last v n]) i := by
  induction ps generalizing i with
  | nil =>
    rw [List.nil_append]
    exact (cell v n i l).symm
  | cons p ps ih =>
    rw [List.cons_append,StripPlan.width] at l
    rw [List.cons_append,stock,StripPlan.bits,StripPlan.before,StripPlan.before]
    split
    · rfl
    rw [ih _ (by omega),Watch.Four.Rail.sameState p (i-p.width) (fun k h => ih k (by omega))]

variable {x : Row} {j : Int} {v : Bits} {n : Nat} {b : Bool} {ps : List Part} {p : Part}

theorem install (h : ∀i : Nat,x (j-1-↑i)=stock v ps i) : Loaded x j ps v := by
  intro k i l
  rw [h,readyAt v ps k i l]

theorem Loaded.next (s : Loaded x j (p::ps) v) (e : StripPlan.Clear x j p) :
    Loaded (frame x p.ticks) (j-↑p.width) ps v := fun k => (s k).again e

theorem Loaded.done (s : Loaded x j [] v) (i : Nat) : x (j-1-↑i)=v i :=
  (s (i+1) i (show i<i+1 by omega)).trans (cell _ _ _ (by omega))

def passes (n : Nat) := List.replicate n (Burst.low .keep) ++ [adapter]
def ticks (n : Nat) := 14*n+16+216
def line (j : Int) (n : Nat) := j-24*↑n-30-326
def Ready (x : Row) (j : Int) (b : Bool) := Weighted.Ready x j (Ruler.pulse b) []

theorem send (h : X x j (!b)) (s : Loaded x j (passes n) (Weighted.back tune)) :
    Ready (frame x (ticks n)) (line j n) (!b) := by
  induction n generalizing x j with
  | zero =>
    have m : Loaded x j [adapter] (Weighted.back tune) := s
    have c := m.next (by intro i l;exact Pass.Letter.clear (u:=some (!b)) h i (by change i+30<32 at l;omega))
    have d : Weighted.Ready (frame x 16) (j-30) (key b) tune := by
      refine ⟨Weighted.tape_of_back c.done,?_⟩
      exact fun i l => (issue h (m 0).first i l).symm
    rw [show ticks 0=16+216 by rfl,Ruler.add,show line j 0=j-30-326 by simp [line]]
    exact adjust d
  | succ n ih =>
    rw [passes,List.replicate_succ,List.cons_append,←passes] at s
    have c := s.next (by intro i l;exact Pass.Letter.clear (u:=some (!b)) h i (by change i+24<28 at l;omega))
    have v := (both h (s 0).first).2
    rw [show ticks (n+1)=14+ticks n by unfold ticks;omega,Ruler.add,
      show line j (n+1)=line (j-24) n by unfold line;omega]
    exact ih v c

end Rule30.TrackSpool.Spindle.Axle
