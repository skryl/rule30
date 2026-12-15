import Rule30.ForwardRhythmTurn

/-!
The first origin trip writes an intermediate bit at the marker
itself. Its measured XOR chooses the second duration. Together
the trips write the requested Queue digit with every older payload
ray unchanged.
-/
namespace Rule30.ForwardRhythm
open Rotor.Front.Pair.Compass
open Queue (budget data panel)
open Pulse (Word)
open CTS (Program)
open ForwardBounce (Desk coast level scale stage)
open ForwardEdge (snap compare literal rank odd)
open ForwardLocal (within rate now total)

def gain (b : Bool) := if b then 68 else 64
def rest (b : Bool) := if b then 834 else 836
def changeAt (k : Nat) (b : Bool) := if b then k+2 else k+6

theorem intermediate (p : Program) (O d k : Nat) (v : Bool) (x : Desk) :
    Rightmost (snap p O (coast d x (x.time+gain v*2^k))) (snap p O x)
      ((panel p).tap (changeAt k v)) := by
  cases v
  · rw [show gain false*2^k=2^(k+6)*1 by
      rw [gain,if_neg (by decide),Nat.pow_add,show 2^6=64 from rfl];omega]
    exact odd p O _ _ d x (by decide)
  rw [show gain true*2^k=2^(k+2)*17 by
    rw [gain,if_pos rfl,Nat.pow_add,show 2^2=4 from rfl];omega]
  exact odd p O _ _ d x (by decide)

theorem payload (p : Program) (O d k : Nat) (v : Bool) (x : Desk) :
    Rightmost (snap p O (coast d x (x.time+gain v*2^k+rest v*2^k))) (snap p O x)
      ((panel p).tap (rank k v)) := by
  rw [Nat.add_assoc]
  cases v
  · rw [show gain false*2^k+rest false*2^k=2^(k+2)*225 by
      rw [gain,rest,if_neg (by decide),if_neg (by decide),Nat.pow_add,show 2^2=4 from rfl];omega]
    exact odd p O _ _ d x (by decide)
  rw [show gain true*2^k+rest true*2^k=2^(k+1)*451 by
    rw [gain,rest,if_pos rfl,if_pos rfl,Nat.pow_succ];omega]
  exact odd p O _ _ d x (by decide)

variable {p : Program} {O n : Nat} {x : Desk} {z : Edge} {w : Word} {i : Int}

theorem Active.between (h : Active p O true n w x i) :
    128*budget (data p).length (scale n w)<budget (data p).length O+now (data p).length x ∧
      budget (data p).length O+now (data p).length x<132*budget (data p).length (scale n w) := by
  obtain ⟨y,s,m⟩ := h.ready.seek h.date (point_level ..)
  have e := Nat.lt_of_le_of_lt s.2.count m.early
  have u := Nat.lt_of_lt_of_le e (within _ (ForwardLocal.front_bound n w))
  rw [rate] at u
  have k := total (data p).length x O
  rw [h.date,point,base,if_pos rfl,ForwardDuet.times,rate] at k
  have g := within (data p).length (ForwardBounce.stage_range n w).2
  rw [rate] at g
  have := ForwardLocal.less (data p).length (ForwardBounce.stage_range n w).1
  omega

theorem Track.before (h : Track p O n w z) (a : Active p O true n w x i) :
    z.port.pose.time≤x.time ∧ now (data p).length z.port.pose<now (data p).length x := by
  have b := a.between.1
  have c := a.date
  rw [point,base,if_pos rfl] at c
  have k := h.early
  have j := total (data p).length z.port.pose O
  have e := h.placed.date
  rw [e,rate] at j
  cases t : z.mode <;> rw [t,factor] at e j <;> simp at e j <;> omega

theorem Track.readback (h : Track p O n w z) (a : Active p O true n w x i) (v : Bool) :
    let d := (data p).length
    let t := x.time+gain v*scale n w
    compare d z.port (now d x) (now d (coast d x t))=v := by
  obtain ⟨e,j⟩ := h.before a
  have g := intermediate p O (data p).length (level n w) v x
  let t := x.time+gain v*scale n w
  let y := coast (data p).length x t
  have u : x.time≤y.time := Nat.le_add_right ..
  have l : now (data p).length x≤now (data p).length y :=
    Nat.add_le_add_right (within _ u) _
  have m : literal (data p).length z.port (now (data p).length x)=
      snap p O x ((panel p).tap (level n w+2)) := h.placed.value e (Nat.le_of_lt j)
  have r : literal (data p).length z.port (now (data p).length y)=
      snap p O y ((panel p).tap (level n w+2)) :=
    h.placed.value (Nat.le_trans e u) (Nat.le_trans (Nat.le_of_lt j) l)
  change (literal _ _ _ ^^ literal _ _ (now (data p).length y))=v
  rw [m,r]
  change Rightmost (snap p O y) (snap p O x) ((panel p).tap (changeAt (level n w) v)) at g
  cases v
  · rw [g.2 _ ((panel p).decreasing (by simp [changeAt])),Bool.xor_self]
  rw [changeAt,if_pos rfl] at g
  rw [Bool.eq_not_of_ne g.1]
  simp

end Rule30.ForwardRhythm
