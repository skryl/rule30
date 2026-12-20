import Rule30.TrackSpoolSpindleWatchFourRailFifoRoute

/-!
The entire instruction stream is present in one initial row.
Each command consumes the seven-state packet left by the previous
command, with no assumption on the cells east of that packet.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo
open Ruler (frame)
open StripPlan (Part)
open StripPlan.Ring (Plan Positive Loaded parts field Regular)
set_option maxRecDepth 7500
set_option maxHeartbeats 8000000

abbrev Schedule := Nat → Map
def layout (w : Schedule) (i : Nat) : Part :=
  gate ((compile (w (i/105)))[i%105]?.getD 5)
def Active (x : Row) (j : Int) (w : Schedule) (i : Nat) (q : Q) :=
  Port x j q ∧ StripPlan.Ring.Loaded x j (layout w) (105*i)
def elapsed (w : Schedule) (i : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => elapsed w i k+ticks (w (i+k))
def drift (w : Schedule) (i : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => drift w i k+width (w (i+k))
def stateAt (w : Schedule) (i : Nat) (q : Q) : Nat → Q
  | 0 => q
  | k+1 => w (i+k) (stateAt w i q k)
def Orbit (x : Row) (j : Int) (w : Schedule) (i : Nat) (q : Q) :=
  ∀k,Active (frame x (elapsed w i k)) (j-↑(drift w i k)) w (i+k) (stateAt w i q k)

theorem positive (w : Schedule) : Positive (layout w) := by
  intro i
  exact (by decide : ∀p : Gate,0<(gate p).width) _

theorem peel (p : Plan) (i k : Nat) (u : List Part)
    (h : ∀n,n<u.length → u[n]?=some (p (i+n))) :
    parts p i (u.length+k)=u++parts p (i+u.length) k := by
  induction u generalizing i with
  | nil => rw [List.length_nil,Nat.zero_add,Nat.add_zero,List.nil_append]
  | cons a u ih =>
    have g : a=p i := Option.some.inj (h 0 (by simp))
    have b (n : Nat) (l : n<u.length) : u[n]?=some (p (i+1+n)) := by
      rw [show i+1+n=i+(n+1) by omega]
      exact h (n+1) (by simp [l])
    rw [List.length_cons,show u.length+1+k=u.length+k+1 by omega,parts,ih _ b,g,
      List.cons_append,show i+1+u.length=i+(u.length+1) by omega]

theorem chunk (w : Schedule) (i k : Nat) :
    parts (layout w) (105*i) (105+k)=path (compile (w i))++parts (layout w) (105*(i+1)) k := by
  have f (n : Nat) (l : n<(path (compile (w i))).length) :
      (path (compile (w i)))[n]?=some (layout w (105*i+n)) := by
    rw [path,List.length_map,size] at l
    rw [path,List.getElem?_map,layout,show (105*i+n)/105=i by omega,
      show (105*i+n)%105=n by omega,List.getElem?_eq_getElem (by rw [size];exact l)]
    rfl
  have a := peel _ _ k _ f
  rw [show (path (compile (w i))).length=105 by rw [path,List.length_map,size],
    show 105*i+105=105*(i+1) by omega] at a
  exact a

variable {x : Row} {j : Int} {q : Q} {w : Schedule} {i : Nat}

theorem Active.next (h : Active x j w i q) :
    Active (frame x (ticks (w i))) (j-↑(width (w i))) w (i+1) (w i q) := by
  have v (k : Nat) := h.2.ready (positive w) (105+k)
  simp only [chunk] at v
  have g (k : Nat) := applyMap h.1 (v k)
  refine ⟨(g 0).1,?_⟩
  intro n
  have t := StripPlan.Ring.room (positive w) (105*(i+1)) (n+1)
  rw [(g (n+1)).2 n t,StripPlan.Ring.stock (positive w) _ _ n t]

theorem Active.run (h : Active x j w i q) : Orbit x j w i q := by
  intro n
  induction n with
  | zero =>
    rw [elapsed,drift,Ruler.origin,Int.natCast_zero,Int.sub_zero,Nat.add_zero,stateAt]
    exact h
  | succ n ih =>
    rw [elapsed,drift,stateAt,Ruler.add,←Nat.add_assoc,
      show j-↑(drift w i n+width (w (i+n)):Nat)=j-↑(drift w i n)-↑(width (w (i+n))) by omega]
    exact ih.next

theorem period (r : Regular w) : Regular (field (layout w) 0) := by
  obtain ⟨m,d,p,h⟩ := r
  apply StripPlan.Ring.regularField (s:=105*m) (l:=105*d)
  refine ⟨by omega,?_⟩
  intro i l
  rw [layout,layout,show (i+105*d)/105=i/105+d by omega,
    show (i+105*d)%105=i%105 by omega,h _ (by omega)]

def seed (w : Schedule) (q : Q) : Row := fun i => if i<0 then field (layout w) 0 (-1-i).toNat
  else if i<15 then (word q).testBit i.toNat else false

theorem start (w : Schedule) (q : Q) : Active (seed w q) 0 w 0 q := by
  constructor
  · intro i l
    rw [seed,if_neg (by omega),if_pos (by omega),show ((0:Int)+↑i).toNat=i by omega]
  intro i
  rw [seed,if_pos (by omega),show (-1-((0:Int)-1-↑i)).toNat=i by omega]

theorem forever (w : Schedule) (q : Q) : Orbit (seed w q) 0 w 0 q := (start w q).run

end Rule30.TrackSpool.Spindle.Watch.Four.Rail.Fifo
