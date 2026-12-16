import Rule30.MovingReelBridge
import Rule30.HiddenTileRestartInverse

/-! Load an arbitrary continuation through the seven-site gate.
The same two moving boundary traces handle all inputs and also
the single-site intervention used to check causal dependence. -/
namespace Rule30.MovingReel
open Packet Plan.Packed
open HiddenTile (Strip)
open HiddenTile.Restart (under realized)

def rail (a b c : Bool) := join 1 12 0xd5 (payload a b c)

def toggle (z : Nat) (e : Bool) := if e then z ^^^ 2^102 else z

def mid (a b c e : Bool) := toggle (evolve (rail a b c) 11) e

def pair (z : Nat) (r : Nat) := evolve z r % 4

def lastLeg (y : Row) : Row :=
  under (pair (mid false false false false)) (-34) 69 (fun i => y (i+34))

def preload (y : Row) : Row :=
  under (pair (rail false false false)) (-103) 11 (lastLeg y)

def same : Nat → Nat → Nat → Bool
  | _,_,0 => true
  | z,u,t+1 => (z%4 == u%4) && same (update 1 z) (update 1 u) t

theorem same.sound {z u t : Nat} (h : same z u t=true) (i : Nat) (l : i<t) :
    pair z i=pair u i := by
  induction t generalizing z u i with
  | zero => omega
  | succ t ih =>
    rw [same,Bool.and_eq_true,beq_iff_eq] at h
    cases i with
    | zero => exact h.1
    | succ i => exact ih h.2 i (by omega)

theorem deliver {x y : Row} {z u n t : Nat} {d : Int}
    (h : Has x (d-t) n z) (l : ∀ i, i<d-t → x i=under (pair u) d t y i)
    (s : same z u t=true) (w : 2*t≤n) : ∀ i, i<d → run x t i=y i := by
  suffices q : ∀ i, i<d → run x (0+t) i=y i by simpa using q
  apply realized (x:=x) (t:=0) l
  intro r k
  rw [Nat.zero_add,Int.natCast_zero,Int.sub_zero,←same.sound s r k]
  apply Strip.trim (p:=evolve z r) (k:=2) _ (Nat.le_refl 2) rfl
  intro i hi
  rw [Ruler.frame,show d-↑t+↑i+↑r=d-↑t+↑r+↑i by omega]
  exact (h.after (m:=2) r (by omega) i hi).symm

structure Linked (x y : Row) (a b c : Bool) : Prop where
  word : Has x (-114) 171 (rail a b c)
  west : ∀ i, i< -114 → x i=preload y i

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem common : ∀ a b c e : Bool,
    same (rail a b c) (rail false false false) 11=true ∧
    same (mid a b c e) (mid false false false false) 69=true :=
  by decide +kernel

variable {x y : Row} {a b c : Bool}

theorem Linked.first (h : Linked x y a b c) : run x 11 (-1)=rule a b c := by
  have w : Has x (-24) 31 (gate a b c true) :=
    ((h.word.split (m:=159)).2.split (m:=81)).2.split (m:=50) |>.1
  rw [show (-1:Int)=(-24:Int)+23 by decide]
  exact emit w

theorem Linked.middle (h : Linked x y a b c) (e : Bool) :
    Has (edit (run x 11) e) (-103) 149 (mid a b c e) := by
  intro i l
  have v := h.word.after (m:=149) 11 (by decide) i l
  change _=run x 11 (-103+i) at v
  cases e
  · simp [mid,toggle,edit,v]
  change (_ ^^^ 2^102).testBit i=_
  rw [Nat.testBit_xor,Nat.testBit_two_pow,v]
  by_cases b : i=102
  · subst i
    simp [edit]
  simp [edit,show (-103:Int)+↑i ≠ -1 by omega,show 102≠i by omega]

theorem Linked.restored (h : Linked x y a b c) (e : Bool) (j : Int) (l : j<0) :
    run (edit (run x 11) e) 69 (j-34)=y j := by
  have g := common a b c e
  have q := deliver (d:=-103) (t:=11) (u:=rail false false false) (y:=lastLeg y)
    (x:=x) (n:=171) (z:=rail a b c)
    (by rw [show (-103:Int)-↑(11:Nat) = -114 by decide]; exact h.word)
    (by rw [show (-103:Int)-↑(11:Nat) = -114 by decide]; exact h.west) g.1 (by decide)
  have r := deliver (d:=-34) (t:=69) (u:=mid false false false false)
    (y:=fun i => y (i+34)) (x:=edit (run x 11) e) (n:=149) (z:=mid a b c e)
    (by rw [show (-34:Int)-↑(69:Nat) = -103 by decide]; exact h.middle e) (by
    rw [show (-34:Int)-↑(69:Nat) = -103 by decide]
    intro i li
    rw [edit,if_neg (by omega)]
    exact q i li) g.2 (by decide)
  simpa using r (j-34) (by omega)

end Rule30.MovingReel
