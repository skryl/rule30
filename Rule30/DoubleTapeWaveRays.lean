import Rule30.DoubleTapeWaveWrite
import Rule30.DoubleTapeSocketEpoch

/-! Every finite patch between the borrow profile and period-101
stock has a full sequence of carry rays. A right return can never
return the entire lower profile on any dyadic multiple. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave
open Ruler
open Transit.Front (Rays)
set_option Elab.async false

def Edges (x : Row) (a b c : Int) (p : Nat) :=
  (∀ i<b, x i=Direction.Cascade.profile a i) ∧ (∀ i>c, x i=stock p i)

theorem march (a : Int) (k : Nat) (i : Int) (hi : i+16*k<a) :
    frame (Direction.Cascade.profile a) (8*k) i=Direction.Cascade.profile (a-16*k) i := by
  induction k generalizing i with
  | zero => simp [Ruler.origin]
  | succ k ih =>
    rw [Nat.mul_succ,Ruler.add,
      show a-16*↑(k+1:Nat)=a-16*k-16 by omega,
      ←Direction.Cascade.profile.advance _ _ (by omega)]
    apply light_cone
    intro j lo top
    exact ih _ (by omega)

private theorem residue (k : Nat) :
    (16: Int)*↑(101*2^(7*k+1):Nat)%4064=3232 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 7*(k+1)+1=7*k+1+7 by omega,Nat.pow_add,←Nat.mul_assoc,
      Int.natCast_mul,show (↑(2^7:Nat):Int)=128 by decide]
    omega

private theorem repeat_eq {x : Row} {t : Nat} (h : frame x t=x) (n : Nat) :
    frame x (t*n)=x := by
  induction n with
  | zero => rw [Nat.mul_zero,Ruler.origin]
  | succ n ih => rw [Nat.mul_succ,Ruler.add,ih,h]

variable {x : Row} {a b c : Int} {p : Nat}

private theorem nonShift (h : Edges x a b c p) (w : Nat)
    (mod : (16:Int)*w%4064=3232) : frame x (8*w)≠x := by
  let n := (a-b).toNat+16*w
  let i := a-4303-4064*n
  have lo : i+16*w<b ∧ i+16*w<a-224 := by unfold i n;omega
  have start : x i=false := by
    rw [h.1 _ (by omega),Direction.Cascade.profile,Direction.Cascade.ether.periodic _ (by omega),
      show (i-a+4304)%4064=1 by unfold i;omega]
    decide
  have endAt : frame x (8*w) i=true := by
    have eq : frame x (8*w) i=frame (Direction.Cascade.profile a) (8*w) i :=
      light_cone (fun _ _ hi => h.1 _ (by omega))
    rw [eq,march _ _ _ (by omega),Direction.Cascade.profile,Direction.Cascade.ether.periodic _ (by omega),
      show (i-(a-16*w)+4304)%4064=3233 by unfold i;omega]
    decide
  intro atEnd
  rw [atEnd,start] at endAt
  contradiction

private theorem different (h : Edges x a b c p) (k : Nat) :
    frame x (808*2^k)≠x := by
  let w := 101*2^(7*k+1)
  intro e
  have time : 808*2^k*2^(6*k+1)=8*w := by
    unfold w
    rw [Nat.mul_assoc,←Nat.pow_add,show k+(6*k+1)=7*k+1 by omega,←Nat.mul_assoc]
  have atEnd := repeat_eq e (2^(6*k+1))
  rw [time] at atEnd
  exact nonShift h w (residue k) atEnd

theorem Edges.rays (h : Edges x a b c p) :
    ∃ r, Rays x 808 r ∧ ∀ d, r d≤c := by
  have tap (k : Nat) : ∃ j, Rightmost (frame x (808*2^k)) x j ∧ j≤c := by
    have high (i : Int) (hi : c<i) : frame x (808*2^k) i=x i := by
      rw [Ruler.same (a:=c+1) (x:=x) (y:=stock p) (fun _ hi => h.2 _ (by omega))
        _ _ (by omega),h.2 _ hi,DoubleTape.phase,stock,stock]
      exact Compass.bit.same (by omega)
    obtain ⟨j,u⟩ := exists_rightmost (different h k) high
    exact ⟨j,u,Int.le_of_not_gt (fun gt => u.1 (high _ gt))⟩
  exact ⟨fun k => Classical.choose (tap k),fun k => (Classical.choose_spec (tap k)).1,
    fun k => (Classical.choose_spec (tap k)).2⟩

theorem Edges.memory (h : Edges x a b c p) :
    ∃ r, Rays x 808 r ∧ (∀ d, r d≤c) ∧
      (∀ m t w, Socket.elapsed x 808 r t w (frame x (808*m+t))=m%2^w) ∧
      ∀ d, ∃ δ<808*2^d, ∀ m, Socket.Pulse x (r d) (808*2^d) (808*2^d*m+δ) := by
  obtain ⟨r,g,hi⟩ := h.rays
  exact ⟨r,g,hi,Socket.count g,Socket.clocks g (by decide)⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave
