import Rule30.TwoFiveVelocityPulse

/-! Match an arbitrary finite lower strip at the selected arrival,
uniformly over all countdown lengths divisible by a dyadic scale.
The marked upper region needs no preparation except the Compass record. -/
namespace Rule30.Two.Feedback.Five.Arrival
open Rotor.Front (shift)
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.DoubleTape
open Direction (prepared)
open Ruler (frame)

def seat (p u v : Bool) (y : Row) :=
  FromRay.install (control p u v) (-7567) 680 (shift y 184)

def Equipped (x : Row) (p u v : Bool) (w : Nat) (y : Row) :=
  Routing.Op.Pins x (7567+w) (seat p u v y)

def upper (x : Row) (p u v : Bool) : Row := fun j =>
  if j<184 then inlet x j else prepared p u v j

def scale (w : Nat) := 4^(w/3)*2^(w%3)

def strike (x : Row) (n : Nat) := frame (inlet x) (129280*n+5910)

variable {x y : Row} {p u v : Bool} {t n w : Nat} {j : Int}

theorem Equipped.tap (a : Equipped x p u v w y) : Tap x p u v := by
  intro i lo hi
  rw [a _ (by omega) hi,seat,FromRay.high _ _ _ _ _ (by omega)]

theorem Equipped.load (a : Equipped x p u v w y) (lo : 184-(w:Int)≤j) (hi : j<184) :
    inlet x j=y j := by
  have same : inlet x j=frame (seat p u v y) 680 (j+ -7751) := by
    rw [inlet,Rotor.Front.move,shift]
    apply light_cone
    intro k bot top
    exact a _ (by omega) (by omega)
  rw [same,seat,FromRay.low _ _ _ _ _ (by omega),shift,
    show j+ -7751- -7567+184=j by omega]

theorem Tap.screen (a : Tap x p u v) (r : Record (size n) x)
    (ht : t<129280*n+5910) (hi : j<201) :
    frame (inlet x) t j=frame (upper x p u v) t j := by
  have lower (k : Int) (hk : k<201) : inlet x k=upper x p u v k := by
    rw [upper]
    split
    · rfl
    exact a.input _ (by omega) hk
  have high (k : Int) (hk : 184≤k) : upper x p u v k=prepared p u v k :=
    if_neg (by omega)
  cases n with
  | zero =>
    induction t generalizing j with
    | zero => rw [Ruler.origin,Ruler.origin,lower _ hi]
    | succ t ih =>
      have prev (k : Int) (top : k≤202) :
          frame (inlet x) t k=frame (upper x p u v) t k := by
        by_cases lo : k<201
        · exact ih lo (by omega)
        rw [a.arrives r _ (by omega) _ (by omega) top,if_neg (by omega)]
        exact (Ruler.same high _ _ (by omega)).symm
      rw [Ruler.add,Ruler.add,Rotor.tick,Rotor.tick,prev _ (by omega),
        prev _ (by omega),prev _ (by omega)]
  | succ n =>
    have e := prepared.edge p u v
    have f : Rightmost (shift (upper x p u v) 201) (stock 820) (-1) :=
      ⟨by rw [shift,high _ (by decide)];exact e.1,
        fun k hk => (high _ (by omega)).trans (e.2 _ hk)⟩
    exact (a.timer r).1.sameLower f lower t (by unfold Direction.count;omega) _ hi

theorem Tap.cover (a : Tap x p u v) (r : Record (size n) x) (hi : j<184) :
    strike x n j=frame (upper x p u v) (129280*n+5910) j := by
  rw [strike,show 129280*n+5910=129280*n+5909+1 by omega,Ruler.add,Ruler.add (upper x p u v)]
  apply light_cone
  exact fun k _ top => a.screen r (by omega) (by omega)

theorem scale.pos (w : Nat) : 0<scale w :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

theorem restore (top : ∀ k≥184, y k=prepared p u v k) (d : scale w ∣ n)
    (lo : 184-(w:Int)≤j) : frame y (129280*n+t) j=frame y t j := by
  have ret : Returns y 184 129280 := by
    intro k hk
    rw [Ruler.same top _ _ hk,top _ hk]
    exact prepared.returns p u v 1 _ hk
  have all := (Direction.Gapped.density ret (by decide) (w/3)).deep (w%3)
  obtain ⟨m,hm⟩ := d
  rw [hm,scale,←Nat.mul_assoc,←Nat.mul_assoc]
  exact all.repeatAt m t _ (by omega)

theorem Equipped.restore (a : Equipped x p u v w y) (r : Record (size n) x)
    (top : ∀ k≥184, y k=prepared p u v k) (d : scale w ∣ n)
    (lo : 184-(w:Int)≤j) (hi : j<184) : strike x n j=frame y 5910 j := by
  have e (k : Int) (hk : 184-(w:Int)≤k) : upper x p u v k=y k := by
    rw [upper]
    split
    · exact a.load hk (by assumption)
    exact (top k (by omega)).symm
  rw [a.tap.cover r hi,Ruler.same e _ _ lo,Arrival.restore top d lo]

end Rule30.Two.Feedback.Five.Arrival
