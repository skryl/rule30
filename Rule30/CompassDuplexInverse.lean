import Rule30.CompassDuplexStart

/-!
A backward sweep from the periodic right edge prepares arbitrary
negative launch numbers. On the left, 38 columns suffice for
synchronization with the periodic part of the opposite clock.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Duplex
open Ruler
open Quick.Decade (Pair push pairs)

def sweepBack (y : Row) (t : Nat) : Nat → Pair
  | 0 => (rail t 9,rail t 10)
  | i+1 => push (y (8-i)) (sweepBack y t i)

def undo (y : Row) (t : Nat) : Row := fun j =>
  if 8<j then rail t j else (sweepBack y t (9-j).toNat).1

theorem undo.east (y : Row) (t : Nat) : East (undo y t) t := fun _ h => if_pos h

private theorem sweepBack.pair (y : Row) (t i : Nat) :
    sweepBack y t i=(undo y t (9-i),undo y t (10-i)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have a : undo y t (9-↑(i+1:Nat))=(sweepBack y t (i+1)).1 := by
      rw [undo,if_neg (by omega),show ((9:Int)-(9-↑(i+1:Nat))).toNat=i+1 by omega]
    rw [a,show (10:Int)-↑(i+1:Nat)=9-i by omega,sweepBack,ih]
    rfl

theorem undo.forward {y : Row} {t : Nat} (h : East y t) : frame (undo y (t+309)) 1=y := by
  funext j
  by_cases hi : 8<j
  · have e := ((undo.east y (t+309)).after 1) j hi
    rw [show t+309+1=t+310 by omega,rail.period] at e
    exact e.trans (h j hi).symm
  obtain ⟨i,rfl⟩ : ∃ i : Nat, j=8-↑i := ⟨(8-j).toNat,by omega⟩
  let u := t+309
  have g : undo y u (8-i)=(sweepBack y u (i+1)).1 := by
    rw [undo,if_neg (by omega),show ((9:Int)-(8-↑i)).toNat=i+1 by omega]
  rw [tick,g,sweepBack,sweepBack.pair,
    show (8:Int)-i+1=9-i by omega,show (8:Int)-i+2=10-i by omega]
  simp [push,localRule,u]

def earlier (x : Row) : Nat → Row
  | 0 => x
  | n+1 => undo (earlier x n) (309*n+309)

theorem earlier.east {x : Row} (h : East x 0) (n : Nat) : East (earlier x n) (309*n) := by
  cases n with
  | zero => exact h
  | succ n => rw [earlier,Nat.mul_succ]; exact undo.east _ _

theorem earlier.after {x : Row} (h : East x 0) (t n : Nat) :
    frame (earlier x (t+n)) t=earlier x n := by
  induction t with
  | zero => rw [Nat.zero_add,origin]
  | succ t ih =>
    rw [Nat.succ_add,earlier,Nat.add_comm t 1,add,undo.forward (earlier.east h _),ih]

theorem East.reverse {x y : Row} {s : Nat} (hx : East x s) (hy : East y s)
    (t : Nat) {r : Int} (h : ∀ j≥r, frame x t j=frame y t j) :
    ∀ j≥r, x j=y j := by
  by_cases e : x=y
  · exact fun j _ => congrFun e j
  obtain ⟨k,d⟩ := exists_rightmost (r:=8) e fun j hj => (hx j hj).trans (hy j hj).symm
  have b : k<r := Int.lt_of_not_ge fun hk => (front d t).1 (h k hk)
  exact fun j hj => d.2 _ (by omega)

def West (x : Row) (a : Int) (t : Nat) :=
  ∀ i : Nat, x (a-i)=Clock.wall t (40+i)

namespace Clock

def tail (t i : Nat) := wall t (40+i)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
private theorem synced (t : Nat) (p : Pair) :
    pairs (tail t) p 38=field (t+17) (40+38) := by
  have q : ∀ d : Fin 18, ∀ b c : Bool,
      pairs (tail d.val) (b,c) 38=field (d.val+17) (40+38) := by decide +kernel
  have a := q ⟨t%18,by omega⟩ p.1 p.2
  rw [show tail (t%18)=tail t by funext i;rw [tail,tail,phase (t:=t%18) (u:=t) (by omega)]] at a
  simp only [field,show (t%18+17)%18=(t+17)%18 by omega] at a
  exact a

theorem locked (t : Nat) (p : Pair) (i : Nat) (hi : 38≤i) :
    pairs (tail t) p i=field (t+17) (40+i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : 38=i+1
    · rw [← e]
      exact synced t p
    rw [pairs,ih (by omega),← Nat.add_assoc,backward,
      phase (t:=t+17+1) (u:=t) (by omega)]
    rfl

end Clock

theorem West.back {x : Row} {a : Int} {t : Nat} (h : West (frame x 1) a t) :
    West x (a-217) (t+7) := by
  let p := (x (a+1),x (a+2))
  have eq (i : Nat) : pairs (Clock.tail t) p i=(x (a+1-i),x (a+2-i)) := by
    induction i with
    | zero => simp [pairs,p]
    | succ i ih =>
      rw [pairs,ih,Clock.tail,← h,tick,
        show a-i+1=a+1-i by omega,show a-i+2=a+2-i by omega,
        show a+1-↑(i+1:Nat)=a-i by omega,show a+2-↑(i+1:Nat)=a+1-i by omega]
      simp [push,localRule]
  intro i
  have g := Clock.locked t p (i+218) (by omega)
  rw [eq,← Nat.add_assoc,show a+1-↑(i+218:Nat)=a-217-i by omega] at g
  exact (congrArg Prod.fst g).trans (Clock.inverse t i)

theorem seed.west (b e : Bool) : West (seed b e) (-40) 0 := by
  intro i
  rw [show (-40:Int)-i= -↑(40+i:Nat) by omega,(seed.starts b e).west]

theorem West.earlier {x : Row} {a : Int} (h : West x a 0) (g : East x 0) (n : Nat) :
    West (Duplex.earlier x n) (a-217*n) (7*n) := by
  induction n with
  | zero => simpa only [Nat.mul_zero,Int.natCast_zero,Int.mul_zero,Int.sub_zero,Duplex.earlier]
  | succ n ih =>
    rw [Nat.mul_succ,show a-217*↑(n+1:Nat)=a-217*n-217 by omega]
    apply West.back
    rw [Duplex.earlier,undo.forward (Duplex.earlier.east g n)]
    exact ih

end Rule30.Rotor.Front.Pair.Compass.Duplex
