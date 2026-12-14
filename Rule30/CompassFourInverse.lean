import Rule30.CompassFourMarker

/-!
Invert one tick in the right-moving frame, on rows that are
blank from ray 54 onward. On the period-155 left background
two inverse ticks have a common bounded synchronization distance.
Consequently every finite amount of backwards preparation gives
another finite patch between the original two periods.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four.Signed
open Ruler
open Quick.Decade (push pull pairs backward)

def reconstruct (y : Row) : Nat → Quick.Decade.Pair
  | 0 => (false,false)
  | i+1 => push (y (53-i)) (reconstruct y i)

def undo (y : Row) : Row := fun j => (reconstruct y (54-j).toNat).1

theorem undo.east (y : Row) : East (undo y) := by
  intro j hj
  rw [undo,show ((54:Int)-j).toNat=0 by omega]
  rfl

theorem reconstruct.pair (y : Row) (i : Nat) :
    reconstruct y i=(undo y (54-i),undo y (55-i)) := by
  have a : undo y (54-i)=(reconstruct y i).1 := by
    rw [undo,show ((54:Int)-(54-i)).toNat=i by omega]
  rw [a]
  cases i with
  | zero =>
    rw [undo.east _ _ (by omega)]
    rfl
  | succ i =>
    rw [undo,show ((54:Int)-(55-↑(i+1:Nat))).toNat=i by omega]
    rfl

theorem undo.forward {y : Row} (h : East y) : frame (undo y) 1=y := by
  funext j
  rw [tick]
  by_cases hi : 54≤j
  · rw [undo.east _ _ hi,undo.east _ _ (by omega),undo.east _ _ (by omega),h j hi]
    rfl
  let i := ((53:Int)-j).toNat
  have a : ((54:Int)-j).toNat=i+1 := by unfold i;omega
  have b : (53:Int)-i=j := by unfold i;omega
  have g : undo y j=(reconstruct y (i+1)).1 := by rw [undo,a]
  rw [g,reconstruct,reconstruct.pair,b,show (54:Int)-i=j+1 by omega,show (55:Int)-i=j+2 by omega]
  simp [push,localRule]

theorem East.after {x : Row} (h : East x) (t : Nat) : East (frame x t) := by
  induction t with
  | zero => rwa [origin]
  | succ t ih =>
    intro j hj
    rw [add,tick,ih j hj,ih _ (by omega),ih _ (by omega)]
    rfl

/-- Equality to the right can also be transported backwards,
given a common blank right exterior. -/
theorem reverse {x y : Row} (a : East x) (b : East y) (t : Nat)
    (h : ∀ j≥0, frame x t j=frame y t j) : ∀ j≥0, x j=y j := by
  by_cases eq : x=y
  · exact fun _ _ => congrFun eq _
  obtain ⟨k,d⟩ := exists_rightmost (r:=53) eq fun j hj =>
    (a j (by omega)).trans (b j (by omega)).symm
  have low : k<0 := Int.lt_of_not_ge fun hk => (front d t).1 (h k hk)
  exact fun j hj => d.2 _ (by omega)

def earlier (x : Row) : Nat → Row
  | 0 => x
  | n+1 => undo (earlier x n)

theorem earlier.east {x : Row} (h : East x) (n : Nat) : East (earlier x n) := by
  cases n with
  | zero => exact h
  | succ n => exact undo.east _

theorem earlier.after {x : Row} (h : East x) (t n : Nat) :
    frame (earlier x (t+n)) t=earlier x n := by
  induction t with
  | zero => rw [Nat.zero_add,origin]
  | succ t ih =>
    rw [Nat.succ_add,earlier,Nat.add_comm t 1,add,undo.forward (earlier.east h _),ih]

private def rail (x : Row) (a : Int) : Quick.Decade.Rail := fun i => x (a-i)

private theorem pull_eq (x : Row) (a : Int) :
    rail x (a+1)=pull (rail (frame x 1) a) (x (a+1),x (a+2)) := by
  have e (i : Nat) :
      pairs (rail (frame x 1) a) (x (a+1),x (a+2)) i=(x (a+1-i),x (a+2-i)) := by
    induction i with
    | zero => simp [pairs]
    | succ i ih =>
      rw [pairs,ih,rail,tick,show a-↑i+1=a+1-i by omega,show a-↑i+2=a+2-i by omega,
        show a+1-↑(i+1:Nat)=a-i by omega,show a+2-↑(i+1:Nat)=a+1-i by omega]
      simp [push,localRule]
  funext i
  rw [pull,e]
  rfl

theorem West.two {z : Row} {a : Int} (w : West z a) (h : East z) :
    West (undo (undo z)) (a-29) := by
  let y := undo z
  let x := undo y
  have d : ∀ i, rail z a (i+0)=Quick.Decade.ground 0 i := w
  have u := pull_eq y a
  have v := pull_eq x (a+1)
  rw [show frame y 1=z from undo.forward h] at u
  rw [show frame x 1=y from undo.forward (undo.east _)] at v
  intro i
  have k := Quick.Decade.two d (x (a+1+1),x (a+1+2)) (y (a+1),y (a+2)) i
  rw [← u,← v,rail,show a+1+1-↑(i+31+0:Nat)=a-29-i by omega] at k
  exact k

theorem West.earlier {z : Row} {a : Int} (w : West z a) (h : East z) (n : Nat) :
    West (Signed.earlier z (2*n)) (a-29*n) := by
  induction n with
  | zero => simpa only [Nat.mul_zero,Int.natCast_zero,Int.mul_zero,Int.sub_zero,Signed.earlier] using w
  | succ n ih =>
    rw [Nat.mul_succ,show a-29*↑(n+1:Nat)=a-29*n-29 by omega]
    exact ih.two (Signed.earlier.east h _)

private theorem cycle (t i : Nat) : Quick.Decade.field (t+512) (i+124)=Quick.Decade.field t i := by
  induction i generalizing t with
  | zero =>
    have s : ∀ k : Fin 10, Quick.Decade.field (k.val+512) (0+124)=Quick.Decade.field k.val 0 := by decide +kernel
    have v := s ⟨t%10,by omega⟩
    simp only [Quick.Decade.field,Nat.mod_mod,show (t%10+512)%10=(t+512)%10 by omega] at v
    exact v
  | succ i ih =>
    rw [Nat.succ_add,backward,backward t i,ih,Quick.Decade.ground,
      show t+512+1=t+1+512 by omega,ih]
    rfl

theorem westAfter (n : Nat) : West (frame base (512*n)) (-1-636*(n:Int)) := by
  have g (m i : Nat) : Quick.Decade.field (512*m) (i+124*m)=Quick.Decade.field 0 i := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ,Nat.mul_succ 124,← Nat.add_assoc,cycle,ih]
  intro i
  rw [frame,show (-1:Int)-636*(n:Int)-i+↑(512*n:Nat)= -1-↑(i+124*n:Nat) by omega,
    stable,Quick.Decade.ground,g]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Four.Signed
