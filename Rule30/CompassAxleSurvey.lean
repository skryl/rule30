import Rule30.CompassAxleCapture

/-!
Survey all survivors, the tentative zero and the stop contact
with the read pair and its two walkers. The third walker charges
only on east ticks. The first long comparison has a distinct speed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Axle

open Queue (budget data)
open Pulse (Word)
open CTS (Program)
open ForwardBounce (Desk coast scale level)
open ForwardEdge (Port At)
open ForwardRhythm (Hit Read Active unit size)
open ForwardLocal (Steps steps rate)

inductive Scan (d : Nat) : Desk → Int → Port → Int → Nat → Prop
  | stop {a x e} : Read d a x e → e.bit=none →
      Scan d a x (e.save d) e.clock e.long
  | next {a x e b z y L} : Read d a x e → e.bit=some b →
      Scan d (e.out d) e.clock z y L → Scan d a x z y e.long

def Probe (d : Nat) (a : Desk) (x : Int) (z : Port) (y v : Int) :=
  ∃ L w, Scan d a x z y L ∧ Steps (-36) 0 (budget d L) w ∧
    Steps (-32) w (budget d (z.pose.time-(a.time+L))) v

variable {p : Program} {O d n L L' : Nat} {a : Desk} {z v : Port}
  {x y r s t : Int} {w : Word}

theorem Scan.unique (f : Scan d a x z y L) (g : Scan d a x v r L') :
    z=v ∧ y=r ∧ L=L' := by
  induction f generalizing v r L' with
  | stop h k =>
    cases g with
    | stop i => obtain rfl := h.unique i;exact ⟨rfl,rfl,rfl⟩
    | next i j => obtain rfl := h.unique i;rw [k] at j;contradiction
  | next h k _ ih =>
    cases g with
    | stop i j => obtain rfl := h.unique i;rw [k] at j;contradiction
    | next i _ l =>
      obtain rfl := h.unique i
      exact ⟨(ih l).1,(ih l).2.1,rfl⟩

theorem Scan.moves (f : Scan d a x z y L) :
    a.time+L≤z.pose.time ∧ a.lag≤z.pose.lag := by
  induction f with
  | stop h =>
    simp only [Hit.save,Hit.out,coast,h.1.1]
    exact ⟨by omega,h.1.2.count⟩
  | next h _ _ ih =>
    simp only [Hit.out,coast,h.1.1] at ih
    exact ⟨by omega,Nat.le_trans h.1.2.count ih.2⟩

theorem scan (g : Active p O false n w a x) :
    let d := (data p).length
    ∃ z, Scan d a x z (size d (scale n w)) (8*unit n) ∧
      At p O z (level n w+2) (92*scale n w) := by
  induction w generalizing n a x with
  | nil =>
    obtain ⟨e,r,b,u,_,h⟩ := g.drain
    obtain ⟨v,i,l,j,q,m,c⟩ := h.stop
    have e : ForwardRhythm.last false n+(v.long+v.short)=92*unit n := by
      rw [ForwardRhythm.last,ForwardRhythm.base,if_neg (by decide),j,q,ForwardRhythm.eight]
      omega
    have k : ForwardBounce.AtLevel (ForwardRhythm.last false n+(v.long+v.short)) (3*n+2) := by
      refine ⟨11,?_⟩
      rw [e,unit,Nat.pow_add,show 2^2=4 from rfl]
      omega
    dsimp only
    rw [ForwardRhythm.empty_scale,show level n []=3*n by simp [level,Queue.limit],←u,
      ←ForwardRhythm.size_width,←c,←e]
    exact ⟨_,.next r b (.stop i l),ForwardRhythm.freeze m _ k⟩
  | cons b w ih =>
    obtain ⟨e,r,h,u,_,g⟩ := g.pop
    obtain ⟨z,m,k⟩ := ih g
    dsimp only
    rw [scale,ForwardBounce.level_pop,←u]
    exact ⟨_,.next r h m,k⟩

theorem Probe.unique (f : Probe d a x z y s) (g : Probe d a x v r t) :
    z=v ∧ y=r ∧ s=t := by
  obtain ⟨_,_,h,i,j⟩ := f
  obtain ⟨_,_,h',i',j'⟩ := g
  obtain ⟨rfl,rfl,rfl⟩ := h.unique h'
  obtain rfl := i.exact.trans i'.exact.symm
  exact ⟨rfl,rfl,j.exact.trans j'.exact.symm⟩

theorem probe (g : Active p O false n w a x) :
    let d := (data p).length
    let Q := budget d (scale n w)
    let A := budget d (ForwardBounce.stage n w)
    let U := budget d (unit n)
    ∃ z, Probe d a x z (512*↑Q) (charge A U Q) ∧
      At p O z (level n w+2) (92*scale n w) := by
  let d := (data p).length
  obtain ⟨z,m,k⟩ := scan g
  have l := m.moves.1
  have b := g.date
  simp only [ForwardRhythm.point,ForwardRhythm.base,if_neg (by decide : ¬false=true),Nat.zero_mul,Nat.zero_add] at b
  have e : budget d (ForwardBounce.stage n w)+budget d (8*unit n)+
      budget d (z.pose.time-(a.time+8*unit n))=92*budget d (scale n w) := by
    rw [←ForwardDuet.times,←ForwardDuet.times,←rate,←b,Nat.add_assoc O,
      Nat.add_assoc O,Nat.add_sub_of_le l,k.date]
  rw [rate d 8] at e
  refine ⟨z,⟨_,_,m,steps ..,?_⟩,k⟩
  suffices charge (budget d (ForwardBounce.stage n w)) (budget d (unit n))
      (budget d (scale n w))=0+(-36)*↑(budget d (8*unit n))+
      (-32)*↑(budget d (z.pose.time-(a.time+8*unit n))) by
    rw [this]; exact steps ..
  rw [charge,rate d 8]
  omega

end Rule30.Rotor.Front.Pair.Compass.Axle
