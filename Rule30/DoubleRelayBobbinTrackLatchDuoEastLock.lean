import Rule30.DoubleRelayBobbinTrackLatchDuoEastRay

/-! Recurrent windows survive a change of the moving command cell.
No assumption is made about the material west of that edited ray. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Blank
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def Holds (x : Row) (a : Int) (p : Nat) := ∀i, a≤i → Ruler.frame x p i=x i

namespace Holds
variable {x y : Row} {a : Int} {p : Nat}

theorem altered (r : Holds x a p) (e : Rightmost y x a) : Holds y a p := by
  intro i l
  have z := Ruler.front e p
  rcases (show a=i ∨ a<i by omega) with g|g
  · subst i
    exact (Bool.eq_not_of_ne z.1).trans
      (by rw [r _ (Int.le_refl _),←Bool.eq_not_of_ne e.1])
  exact (z.2 i g).trans ((r i l).trans (e.2 i g).symm)

theorem double (r : Holds x a p) : Holds x (a-1) (p*2) := by
  intro i l
  rw [Nat.mul_two,Ruler.add]
  by_cases m : Ruler.frame x p (a-1)=x (a-1)
  · have y : ∀j≥a-1,Ruler.frame x p j=x j := by
      intro j g
      rcases (show a-1=j ∨ a-1<j by omega) with e|e
      · rwa [←e]
      exact r _ (by omega)
    exact (Ruler.same y p i l).trans (y i l)
  have h : Rightmost (Ruler.frame x p) x (a-1) := ⟨m,fun j g => r j (by omega)⟩
  have q := Ruler.front h p
  rcases (show a-1=i ∨ a-1<i by omega) with e|e
  · subst i
    rw [Bool.eq_not_of_ne q.1,Bool.eq_not_of_ne h.1,Bool.not_not]
  exact (q.2 i e).trans (r i (by omega))

theorem extend (r : Holds x a p) (w : Nat) : Holds x (a-↑w) (p*2^w) := by
  induction w with
  | zero => simpa
  | succ w ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc,Int.natCast_succ,show a-(↑w+1)=a-↑w-1 by omega]
    exact ih.double

theorem turns (r : Holds x a p) (n : Nat) : Holds x a (p*n) := by
  induction n with
  | zero => intro i _;rw [Nat.mul_zero,Ruler.origin]
  | succ n ih =>
    intro i e
    rw [Nat.mul_succ,Ruler.add]
    exact (Ruler.same ih _ i e).trans (r i e)

theorem copy (r : Holds x a p) (n t : Nat) (b : Int) (l : a≤b-↑t) :
    run x (t+p*n) (b+↑(p*n))=run x t b := by
  have u := Ruler.same (r.turns n) t (b-↑t) l
  rw [←Ruler.add,Ruler.frame,Ruler.frame,Nat.add_comm (p*n),Int.natCast_add,
    show b-↑t+(↑t+↑(p*n:Nat))=b+↑(p*n:Nat) by omega,Int.sub_add_cancel] at u
  exact u

end Holds

variable (P v : Word)

def band (i d : Nat) := 4*stepSize P v i * 2^width P v i d

theorem holds (i : Nat) :
    Holds (run (row P v) (tick P v i)) (site P v i 0) (4*stepSize P v i) := by
  let q := gate P v
  have u := q.decreasing (show 3*i+1<3*i+2 by omega)
  have b := frame P v i 0
  simp only [Nat.mul_zero,Nat.add_zero,delay,date] at b
  intro a l
  have g : q.tap (3*i+2)<a-↑(tick P v i) := by
    simp only [site,date,delay,Nat.mul_zero,Nat.add_zero] at l
    unfold q at u ⊢;omega
  have m := q.periodic (opening P v i) (3*i+2) 1 _ g
  have aeq : q.P*(opening P v i+2^(3*i+2)*1)+1=tick P v i+4*stepSize P v i := by
    rw [clock,Nat.mul_one,Nat.mul_add,Nat.add_right_comm,Nat.pow_add 2 (3*i) 2,
      stepSize,show 2^2=4 from rfl]
    unfold q
    ac_rfl
  rw [←b,q.fromSeed,aeq,Ruler.frame,Ruler.frame,Int.natCast_add,
    Int.sub_add_cancel,show a-↑(tick P v i)+(↑(tick P v i)+↑(4*stepSize P v i:Nat))=
      a+↑(4*stepSize P v i:Nat) by omega] at m
  rw [Ruler.frame,←run_add,row,TrackOrigin.literalRow]
  rw [row,TrackOrigin.literalRow] at m
  exact m

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Blank
