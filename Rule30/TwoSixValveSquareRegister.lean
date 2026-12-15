import Rule30.TwoSixValveSquareResume

/-!
At a macro-boundary either selected raw predicate can be reversed.
The other register may keep its full unbounded value. Choose any
new count consistent with the changed predicate and settle only
the suffix after that ray.
-/
namespace Rule30.Two.Six.Valve.Square
open Ray.Field (Board Calibrated)
open Ray (Table)
open Track (Machine Line Listen)
open Dual (Encodes offset)
open Dual.Pulse (index)
variable {m : Nat}

def reg (c : Ray.State m) (axis : Bool) := if axis then c.x else c.y

def setReg (c : Ray.State m) (axis : Bool) (r : Nat) : Ray.State m :=
  if axis then {c with x:=r} else {c with y:=r}

def span (axis : Bool) := (if axis then 0 else 2)+1

def Pair (s : Board) (i x y : Nat) :=
  s.read i=decide (x=0) ∧ s.read (i+1)=false ∧ s.read (i+2)=decide (0<y)

structure Represents (s : Board) (v : Machine (count m)) (c : Ray.State m) : Prop where
  pc : v.pc=ready c.pc
  entry : ∃ a, Encodes s v a ∧ data a.2=digit (number (2*c.x) (2*c.y))

variable {s t : Board} {v : Machine (count m)} {p : Table m} {c : Ray.State m}
variable {i r n : Nat} {axis : Bool}

theorem represents_at (h : Calibrated s) (u : Head s)
    (e : Reach s (table p) (config c) (2*n) v) :
    Represents s v (iterateSource (Two.step p) c n) := by
  obtain ⟨a,b⟩ := state p c n
  have y := represents h u e
  exact ⟨y.pc.trans a,_,y,b⟩

theorem Represents.low (g : Represents s v c) :
    Pair (s.after v.port.now) (offset v) c.x c.y := by
  obtain ⟨a,h,y⟩ := g.entry
  obtain ⟨w,e,t⟩ := h.record
  have l := h.valid.1
  have r := e.tape.word w.length (by simp;exact l)
  rw [List.getElem_append_right (Nat.le_refl _)] at r
  have f : ∀ a b c x y z, Log.triple a b c=Log.triple x y z →
      a=x ∧ b=y ∧ c=z := by decide
  simp only [Nat.sub_self,List.getElem_map] at r
  have z : a.2[0]=digit (number (2*c.x) (2*c.y)) 0 := by
    rw [←y,data,List.getElem?_eq_getElem l];rfl
  rw [z,symbol] at r
  rw [offset,t]
  exact f _ _ _ _ _ _ r

theorem index_lower (v : Machine (count m)) (p : Table (count m)) : 8≤index p v := by
  have q : 8≤Ray.ROM.length (count m) := by
    unfold Ray.ROM.length
    rw [Nat.mul_succ]
    have a := Nat.le_mul_of_pos_right (Ray.ROM.span (count m))
      (show 0<count m by unfold count;omega)
    unfold Ray.ROM.span count at a ⊢
    omega
  unfold index offset Log.address
  omega

theorem pin (h : Pair s i c.x c.y)
    (e : Edge s t (i+if axis then 0 else 2)) (a : (reg c axis=0 ↔ 0<r)) :
    Pinned t i (span axis) (Dual.symbol (data (start (config (setReg c axis r))).2 0)) := by
  simp only [start,read,config,symbol]
  intro j b
  cases axis with
  | true =>
    have x : decide (r=0)= !decide (c.x=0) := by
      simp only [reg,if_true] at a
      cases r <;> cases h0 : c.x <;> simp [h0] <;> omega
    have z : j=0 := by simp [span] at b;omega
    subst j
    have k : t.read i= !(s.read i) := e.bit
    simp only [setReg,if_true,x,Nat.add_zero,k,h.1]
    exact (show ∀ a b, a=(Log.triple a false b).testBit 0 by decide) _ _
  | false =>
    have x : decide (0<r)= !decide (0<c.y) := by
      simp only [reg,Bool.false_eq_true,if_false] at a
      cases r <;> cases h0 : c.y <;> simp [h0] <;> omega
    have z : j=0 ∨ j=1 ∨ j=2 := by simp [span] at b;omega
    have k : t.read (i+2)= !(s.read (i+2)) := e.bit
    have y : ∀ a b, (Log.triple a false b).testBit 0=a ∧
        (Log.triple a false b).testBit 1=false ∧ (Log.triple a false b).testBit 2=b := by decide
    simp only [setReg,Bool.false_eq_true,if_false,x]
    rcases z with rfl|rfl|rfl
    · rw [(y ..).1,Nat.add_zero,e.old _ (by simp),h.1]
    · rw [(y ..).2.1,e.old _ (by simp),h.2.1]
    rw [(y ..).2.2,k,h.2.2]

end Rule30.Two.Six.Valve.Square
