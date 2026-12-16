import Rule30.TagRelayApexLossCheck

/-! After the lost 0110, the original zero-delay contact still reaches
the receiver. The two western clock wires stay synchronized. -/
namespace Rule30.TagRelay.Apex.Loss
open HiddenTile
open Rotor.Front.Pair.Compass (stock Lane)
open Ruler (frame)
open Fir (view)

variable {x y : Row} {j : Int} {n t : Nat}

private theorem early (x : Row) (h : j+2*↑t< -1635) :
    frame (cut x) t j=frame x (1404+t) j := by
  rw [Ruler.add,frame,frame]
  apply light_cone
  intro k _ u
  rw [cut,if_neg (by omega)]

theorem matched (h : Trigger x 5) (l : j≤ -1735) :
    frame (cut x) 96 j=frame x 1500 j := by
  by_cases a : j< -3064
  · exact early x (by omega)
  let r := (j+3064).toNat
  have u : r<width 5 := by
    change r<1330
    unfold r;omega
  have p := (restored h r u).symm.trans (h.prefix r u)
  rw [view,show (-3064:Int)+(0+↑r)=j by unfold r;omega,
    show tick 5=1500 by rfl,show (-3064:Int)+↑(1500:Nat)+↑r=j+↑(1500:Nat) by unfold r;omega] at p
  exact p

theorem lane (h : Trigger x 5) : Lane .right (frame (cut x) 96) 1590 (-1739) := by
  have z : Lane .right (frame x 1500) 1590 (-1739) := h.entered.2
  refine ⟨z.1,⟨?_,0,by decide,fun _ l => False.elim (Nat.not_lt_zero _ l)⟩,?_⟩
  · intro k l
    change k<5 at l
    rw [matched h (by omega)]
    exact z.2.1.1 k l
  intro k l
  rw [matched h (by omega)]
  exact z.2.2 k l

private theorem extend (g : Corridor x n 5) :
    ∃y,Trigger y 5 ∧ ∀j,plan.rail n-2≤j → x j=y j := by
  let y : Row := fun j => if j<0 then west j else x j
  refine ⟨y,⟨fun j q => if_pos q,?_⟩,?_⟩
  · intro k l
    rw [←samePulse,←g.2.2 _ l]
    simp [y,show ¬(k:Int)<0 by omega]
  intro j l
  unfold y
  split
  · exact g.2.1 _ l ‹_›
  rfl

private theorem common (e : ∀j,plan.rail n-2≤j → x j=y j) (a : plan.rail n-2≤j) :
    frame (cut x) t j=frame (cut y) t j := by
  refine Ruler.same (a:=plan.rail n-2) ?_ _ _ a
  intro k l
  rw [cut,cut,Ruler.same e _ _ l]

def flight (n : Nat) := 96+10*n

theorem column (g : Corridor x n 5) (a : plan.rail n-2≤ -1643-↑t) :
    frame (cut x) t (-1643-↑t)=
      if t<96 then report.testBit t else stock (1494+t) (-1643-↑t) := by
  obtain ⟨y,h,e⟩ := extend g
  rw [common e a]
  by_cases l : t<96
  · rw [if_pos l,sensor_bit h l]
  rw [if_neg l]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [Ruler.add,←Nat.add_assoc]
  exact Ash.corridor (lane h) (by omega)

private theorem carrier (g : Corridor x n 5) (u : t≤flight n)
    (a : plan.rail n-2≤j) (v : j<plan.rail n) :
    frame (cut x) t j=frame x (1404+t) j := by
  have z : plan.rail n= -1736-9*↑n := rfl
  have d : plan.date n=1500+10*n := rfl
  have m := g.1
  unfold flight at u
  by_cases l : t<96
  · exact early x (by omega)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  obtain ⟨y,h,e⟩ := extend g
  rw [common e a,g.sent.fence (by omega) a v,Ruler.add]
  rw [show plan.phase+(1404+(96+s))=1590+s by change 90+_= _;omega]
  by_cases b : s<10*n
  · exact Ivy.secure (lane h) n s b j (by omega)
  rw [show s=10*n by omega,Ivy.reached ((lane h).right n).1 j (by omega),if_neg (by omega)]

theorem lower (g : Corridor x n 5) (u : t≤flight n) (v : j<plan.rail n) :
    frame (cut x) t j=frame x (1404+t) j := by
  induction t generalizing j with
  | zero =>
    have z : plan.rail n= -1736-9*↑n := rfl
    exact early x (by omega)
  | succ t ih =>
    by_cases a : j<plan.rail n-2
    · rw [advance,Nat.add_succ,advance,ih (by omega) (by omega),ih (by omega) (by omega),
        ih (by omega) (by omega)]
    exact carrier g u (by omega) v

theorem contact (g : Corridor x n 5) (v : j≤plan.rail n+1) :
    frame (cut x) (flight n) j=frame x (plan.date n) j := by
  have z : plan.rail n= -1736-9*↑n := rfl
  have b : 1404+flight n=plan.date n := by change 1404+(96+10*n)=1500+10*n;omega
  by_cases a : j<plan.rail n
  · rw [←b]
    exact lower g (Nat.le_refl _) a
  obtain ⟨y,h,e⟩ := extend g
  have u := g.sent.last (j:=j) (by omega) (by change j≤plan.rail n+2*0+1;omega)
  rw [show plan.offset 5=0 by rfl] at u
  simp only [Nat.mul_zero,Nat.add_zero,Int.natCast_zero,Int.mul_zero,Int.add_zero] at u
  rw [common e (by omega),flight,Ruler.add,Ivy.reached ((lane h).right n).1 j (by omega),u,
    show -1739-9*↑n+3=plan.rail n by omega,
    show plan.phase+plan.date n=1590+10*n by change 90+(1500+10*n)=_;omega]

end Rule30.TagRelay.Apex.Loss
