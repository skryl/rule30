import Rule30.TwoFiveVelocityArrival

/-! Convert the actual distance of a Compass marker to the number
of restored countdowns before the next arithmetic write. This tape
is fixed for all distances and the original record is untouched. -/
namespace Rule30.Two.Feedback.Five.Arrival
open Rotor.Front (shift move)
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.DoubleTape
open Direction (prepared Timer)
open Ruler (frame)

/-- The admitted Compass magnitudes. -/
def size : Nat → Nat
  | 0 => 0
  | n+1 => 568+576*n

def control (p u v : Bool) : Row :=
  shift (FromRay.install (shift (stock 0) (-7751)) 201 680
    (shift (prepared p u v) 201)) 7751

def Tap (x : Row) (p u v : Bool) := Routing.Op.Pins x 7567 (control p u v)

def inlet (x : Row) := frame (shift x (-7751)) 680

variable {x : Row} {n : Nat} {p u v : Bool}

theorem Tap.input (a : Tap x p u v) (j : Int) (lo : 184≤j) (hi : j<201) :
    inlet x j=prepared p u v j := by
  have e : inlet x j=frame (shift (control p u v) (-7751)) 680 j := by
    apply light_cone
    intro i low high
    exact a (i+ -7751) (by omega) (by omega)
  rw [e,control,show shift (shift (FromRay.install (shift (stock 0) (-7751)) 201 680
      (shift (prepared p u v) 201)) 7751) (-7751)=
      FromRay.install (shift (stock 0) (-7751)) 201 680 (shift (prepared p u v) 201) by
        funext i;rw [shift,shift,show i+ -7751+7751=i by omega],
    FromRay.low _ _ _ _ _ hi,shift,Int.sub_add_cancel]

theorem Tap.high (a : Tap x p u v) (t : Nat) (j : Int) (lo : 201≤j) :
    frame (inlet x) t j=frame (full false x) (680+t) (j-7751) := by
  have e (i : Int) (hi : 201≤i) : shift x (-7751) i=shift (full false x) (-7751) i := by
    rw [shift,shift,full]
    split
    · rw [a _ (by omega) (by omega),control,shift,show i+ -7751+7751=i by omega,
        FromRay.high _ _ _ _ _ hi,shift,Bool.false_and,Bool.xor_false]
    rfl
  rw [inlet,←Ruler.add,Ruler.same e _ j lo,move,shift]
  rfl

theorem Tap.timer (a : Tap x p u v) (r : Record (size (n+1)) x) :
    Timer (inlet x) (n+1) p u v := by
  have l := r.noKick
  rw [form,gap,size,if_neg (by omega),if_neg (by omega)] at l
  let y := frame (full false x) 680
  have b := (l.right 68).1
  rw [show 10*68=680 by decide,Nat.zero_add] at b
  let z := shift y (-7550)
  refine ⟨⟨z,⟨?_,?_⟩,?_,⟨?_,⟨0,by decide,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩⟩,?_⟩,
    a.input⟩
  · have hi : z (-1)=stock 820 (-1) := by
      rw [show z (-1)=y (-7551) by unfold z;rw [shift];congr 1]
      unfold y
      rw [b.early _ (by omega)]
      decide
    change inlet x 200≠_
    rw [hi,a.input 200 (by decide) (by decide)]
    exact (prepared.edge p u v).1
  · intro j hj
    have e := a.high 0 (j+201) (by omega)
    rw [Ruler.origin,show j+201-7751=j+ -7550 by omega] at e
    exact e
  · unfold Aligned Direction.count
    change _=90
    omega
  · intro i hi
    change i<5 at hi
    change y (1681+1818*Direction.count (n+1)+i+ -7550)=_
    rw [show (1681:Int)+1818*Direction.count (n+1)+i+ -7550=
      202*↑(568+576*n:Nat)-5-9*↑(68:Nat)+i by unfold Direction.count;omega]
    exact b.2.1.1 i hi
  intro i hi
  have eq := b.early (i+ -7550) (by unfold Direction.count at hi;omega)
  rw [Bool.false_and,Bool.xor_false]
  apply eq.trans
  rw [stock,stock]
  exact bit.same (by omega)

theorem Tap.arrives (a : Tap x p u v) (r : Record 0 x)
    (t : Nat) (ht : t≤5910) (j : Int) (lo : 201≤j) (hi : j≤202) :
    frame (inlet x) t j=
      (if t=5910 then false else frame (prepared p u v) t j) := by
  rw [a.high _ _ lo,west r.noKick _ (by omega) _ (by omega) (by omega)]
  by_cases endp : t=5910
  · simp [endp]
  rw [if_neg (by omega),if_neg endp]
  have eq := (Ruler.front (prepared.edge p u v) t).2 (j-201) (by omega)
  rw [move,shift,Int.sub_add_cancel,phase] at eq
  rw [eq,stock,stock]
  exact bit.same (by omega)

theorem Tap.quiet (a : Tap x p u v) (r : Record 0 x) (t : Nat) (ht : t≤5910)
    (j : Int) (lo : 184≤j) (hi : j<201) :
    frame (inlet x) t j=frame (prepared p u v) t j := by
  induction t generalizing j with
  | zero => rw [Ruler.origin,Ruler.origin,a.input _ lo hi]
  | succ t ih =>
    have prev (i : Int) (low : 184≤i) (high : i≤202) :
        frame (inlet x) t i=frame (prepared p u v) t i := by
      by_cases early : i<201
      · exact ih (by omega) i low early
      rw [a.arrives r _ (by omega) _ (by omega) high,if_neg (by omega)]
    rw [Ruler.add,Ruler.add,Rotor.tick,Rotor.tick,prev _ lo (by omega),
      prev _ (by omega) (by omega),prev _ (by omega) (by omega)]

end Rule30.Two.Feedback.Five.Arrival
