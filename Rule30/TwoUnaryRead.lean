import Rule30.TwoUnary
import Rule30.Odometer

/-!
Snapshot readback for the two-counter equality and order programs.
Recover the two original unary lengths by inverting the current
row, using the displacement of its right edge. The fuel can be
increased until the decoder succeeds. No instruction count or
earlier row is supplied. This reader is independent of the raw
test taps used by the control observer.
-/
namespace Rule30.Two.Unary
open Double (Edge rewind)
open Double.Live
open Compare (PC)

def width (w : Nat) := if w=0 then 0 else w.log2+1

theorem initial_edge (w i j : Nat) :
    Edge (encoder.row (input i j w)) (width w) := by
  rw [prepare]
  by_cases z : w=0
  · subst w
    constructor
    · exact (fits_seed _ _ _ 0).trans rfl
    intro k l
    have e : 0<k := l
    rw [seed,if_neg (by omega)]
    simp
  rw [width,if_neg z,Int.natCast_add,Int.natCast_one,Int.add_comm]
  constructor
  · rw [seed_right,Nat.testBit_to_div_mod]
    have l := Nat.log2_self_le z
    have u := Nat.lt_log2_self (n:=w)
    rw [Nat.pow_succ] at u
    rw [Nat.div_eq_of_lt_le (k:=1) (by omega) (by omega)]
    rfl
  exact fun k l => seed_blank _ _ _ k l

theorem after_edge (w i j t : Nat) :
    Edge (run (encoder.row (input i j w)) t) (↑(width w)+↑t) := by
  induction t with
  | zero => simpa [run] using initial_edge w i j
  | succ t ih =>
    rw [run,Int.natCast_succ,← Int.add_assoc]
    constructor
    · rw [Rule30.step,localRule,Int.add_sub_cancel,ih.1,ih.2 _ (by omega),ih.2 _ (by omega)]
      rfl
    intro k h
    rw [Rule30.step,localRule,ih.2 (k-1) (by omega),ih.2 k (by omega),ih.2 (k+1) (by omega)]
    rfl

def count (x : Row) (off k : Nat) :=
  Odometer.first (fun n => run x (64*(n+1)+off) 0) k

private theorem first_missing (f : Nat → Bool) (a k : Nat)
    (h : ∀ n, f n=true ↔ a≤n) : Odometer.first f k=min a k := by
  obtain ⟨u,v,g⟩ := Odometer.first_spec f k
  have p : Odometer.first f k≤a := by
    apply Classical.byContradiction
    intro z
    have q : f a=false := v a (by omega)
    exact Bool.noConfusion ((h a).2 (Nat.le_refl _) |>.symm.trans q)
  by_cases t : f (Odometer.first f k)=true
  · have := (h _).mp t
    omega
  have := g (Bool.eq_false_iff.mpr t)
  omega

theorem counts (i j w k : Nat) :
    count (encoder.row (input i j w)) 57 k=min i k ∧
    count (encoder.row (input i j w)) 59 k=min j k := by
  rw [prepare]
  have h := fits_seed (unary i) (unary j) w
  constructor
  · apply first_missing
    intro n
    rw [h.emit,level_b,unary,Bool.not_eq_true',decide_eq_false_iff_not];omega
  apply first_missing
  intro n
  rw [h.emit,level_c,unary,Bool.not_eq_true',decide_eq_false_iff_not];omega

def snapshot (lt : Bool) (i j t : Nat) : Config PC :=
  let n := t/64
  if t%64=0 then ⟨.x,i-n,j-n⟩
  else if t%64=2 then ⟨if n=i then .check else .y,i-n-1,j-n⟩
  else if j<i then ⟨.growY,i-j-1,n-j⟩
  else if decide (i<j)==lt then ⟨.stop,0,j-i-1⟩
  else ⟨.growX,n-i,j-i-1⟩

/-- Only the length of the initial right word matters. Use zero
for the blank right-hand payload. The location of the last one
is a property of the present row. -/
def read (lt : Bool) (len : Nat) (x : Row) (e : Int) (k : Nat) : Option (Config PC) :=
  let t := (e-len).toNat
  let y := rewind x e t
  let i := count y 57 k
  let j := count y 59 k
  if i<k ∧ j<k then some (snapshot lt i j t) else none

theorem read_at (lt : Bool) (i j w t k : Nat) (e : Int)
    (h : Edge (run (encoder.row (input i j w)) t) e) :
    read lt (width w) (run (encoder.row (input i j w)) t) e k =
      if i<k ∧ j<k then some (snapshot lt i j t) else none := by
  have r := Double.Edge.unique h (after_edge w i j t)
  have p : rewind (run (encoder.row (input i j w)) t) e t=encoder.row (input i j w) :=
    Double.rewind.exact (fun q l => (initial_edge w i j).2 q (by omega))
  simp only [read,show (e-↑(width w)).toNat=t by omega,p,(counts i j w k).1,(counts i j w k).2]
  by_cases a : i<k ∧ j<k
  · rw [if_pos a,if_pos (by omega),Nat.min_eq_left (by omega),Nat.min_eq_left (by omega)]
  rw [if_neg a,if_neg (by omega)]

theorem corresponds {lt : Bool} {w : Nat} {s : Config PC} {x : Row}
    (h : Rel lt w s x) :
    ∃ i j t, x=run (encoder.row (input i j w)) t ∧ snapshot lt i j t=s := by
  cases h with
  | x i j n a b =>
    refine ⟨i,j,64*n,rfl,?_⟩
    rw [snapshot,if_pos (by omega),show 64*n/64=n by omega]
  | y i j n a b =>
    refine ⟨i,j,64*n+2,(run_add ..).symm,?_⟩
    simp only [snapshot,show (64*n+2)/64=n by omega]
    rw [if_neg (by omega),if_pos (by omega),if_neg (by omega)]
  | check i j b =>
    refine ⟨i,j,64*i+2,(run_add ..).symm,?_⟩
    simp only [snapshot,show (64*i+2)/64=i by omega]
    rw [if_neg (by omega),if_pos (by omega),if_pos trivial,Nat.sub_self]
  | growX i j n b g =>
    refine ⟨i,j,64*i+(59+64*n),(run_add ..).symm,?_⟩
    simp only [snapshot,show (64*i+(59+64*n))/64=i+n by omega,beq_iff_eq]
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg g,Nat.add_sub_cancel_left]
  | growY i j n a =>
    refine ⟨i,j,64*j+(59+64*n),(run_add ..).symm,?_⟩
    simp only [snapshot,show (64*j+(59+64*n))/64=j+n by omega]
    rw [if_neg (by omega),if_neg (by omega),if_pos a,Nat.add_sub_cancel_left]
  | stop i j b g =>
    refine ⟨i,j,64*i+59,(run_add ..).symm,?_⟩
    simp only [snapshot,beq_iff_eq]
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos g]

theorem decoded {lt : Bool} {w : Nat} {s : Config PC} {x : Row}
    (h : Rel lt w s x) :
    ∃ e k, Edge x e ∧ ∀ fuel,
      read lt (width w) x e fuel=if k<fuel then some s else none := by
  obtain ⟨i,j,t,rfl,rfl⟩ := corresponds h
  refine ⟨_,max i j,after_edge w i j t,?_⟩
  intro fuel
  rw [read_at lt i j w t fuel _ (after_edge w i j t)]
  simp only [show max i j<fuel ↔ i<fuel ∧ j<fuel by omega]

theorem functional {lt : Bool} {w : Nat} {s r : Config PC} {x : Row}
    (h : Rel lt w s x) (g : Rel lt w r x) : s=r := by
  obtain ⟨e,k,a,b⟩ := decoded h
  obtain ⟨f,l,d,c⟩ := decoded g
  rw [Double.Edge.unique a d] at b
  have z := b (k+l+1)
  rw [c,if_pos (by omega),if_pos (by omega)] at z
  exact Option.some.inj z.symm

end Rule30.Two.Unary
