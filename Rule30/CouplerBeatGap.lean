import Rule30.CouplerBeatSpeed

/-! No first disagreement trajectory can remain between the two
slopes 2/3 and 1. The finite-duration version keeps explicit offsets. -/
namespace Rule30.Coupler.Beat.Wake
open Center.Reverse (word short crop tail)
open Center (word_bit driven)
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option Elab.async false

variable {x y : Row} {a b i j : Int} {p r v n t f : Nat}

variable {d : Nat → Int} {l u : Int}

theorem deadline (h : Path x a d) (b : d 0≤u)
    (s : 2*(n:Int)+l≤3*d n) (w : ∀t≤n,d t≤(t:Int)+u) :
    (n:Int)≤max (5*(u-d 0)+41) (45*u-30*d 0+531-5*l) := by
  let t := (5*(u-d 0)+42).toNat
  have c : (t:Int)=5*(u-d 0)+42 := by unfold t;omega
  by_cases e : n<t
  · omega
  have v := w t (by omega)
  have r : cost x a d t<1024 := by
    apply Nat.lt_of_not_ge
    intro q
    have y := (fast (t:=0) (n:=t) h (by simpa using q)).2
    rw [Nat.zero_add] at y
    omega
  have g := (slow h r (n-t)).2
  rw [Nat.add_sub_of_le (by omega)] at g
  omega

theorem duration (h : Path x a d) (s : ∀t≤n,2*(t:Int)+l≤3*d t)
    (w : ∀t≤n,d t≤(t:Int)+u) :
    (n:Int)≤45*u-30*d 0+531-5*l := by
  have r := s 0 (by omega)
  have b : d 0≤u := by simpa using w 0 (by omega)
  have z := deadline h b (s n (by omega)) w
  omega

theorem gap : Gap := by
  intro x a d h l u s w
  let n := (45*u-30*d 0+531-5*l).toNat+1
  have e := duration h (n:=n) (l:=l) (u:=u) (fun t _ => s t) (fun t _ => w t)
  unfold n at e
  omega

end Rule30.Coupler.Beat.Wake
