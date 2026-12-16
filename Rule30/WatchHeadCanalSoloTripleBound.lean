import Rule30.WatchHeadCanalSoloTripleMerge

/-! Any observer restricted to the complete strict western
space-time half-plane has the same obstruction. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Triple
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Wait (rawStep roll)
open Packet (agree)

def code (x : Row) (j : Int) :=
  (x j).toNat+2*(x (j+1)).toNat+4*(x (j+2)).toNat
def West (j : Int) (g : Row → Prop) :=
  ∀x y,Hidden x y j → (g x ↔ g y)
def Computes (x : Row) (j : Int) (m : Nat) (g : Row → Prop) :=
  ∀y,Same y x j → (g y ↔ m.testBit (code y j)=true)

def allowed (p : Bool) (m : Nat) : Bool :=
  (m.testBit 2 == m.testBit 6) && (m.testBit 3 == m.testBit 7) &&
  (m.testBit 3 == m.testBit 5) && (m.testBit 1 == m.testBit (if p then 2 else 3))

variable {x : Row} {j : Int} {g : Row → Prop} {m : Nat}

theorem westClock (l : 0<j) : West j Alarm := by
  intro u v h
  unfold Alarm
  apply exists_congr
  intro t
  rw [h _ _ l,h t _ l]

theorem equal (w : West j g) (h : Computes x j m g)
    {a b : Row} {r s : Nat} (p : Same a x j) (q : Same b x j)
    (e : Hidden a b j) (f : code a j=r) (d : code b j=s) :
    m.testBit r=m.testBit s := by
  have z := (h a p).symm.trans ((w a b e).trans (h b q))
  rw [f,d] at z
  exact Bool.eq_iff_iff.mpr z

def pair (x : Row) (j : Int) (c : Bool) : Row :=
  fun i => if i<j then x i else if i=j then c else true

theorem masked (w : West j g) (h : Computes x j m g) (c : Bool) :
    m.testBit (c.toNat+2)=m.testBit (c.toNat+6) := by
  let a := pair x j c
  have y : a (j+2-1)=true := by
    simp [a,pair,show ¬j+2-1<j by omega,show j+2-1≠j by omega]
  have z (p : Int) : Same (wave a (j+2) p) x j := by
    intro i l;rw [untouched _ _ _ i (by omega)];exact if_pos l
  refine equal w h (z 1) (z 0) (fun t i l => (shield y t i (by omega)).symm) ?_ ?_
  all_goals
    simp [code,wave,a,pair,show j<j+2 by omega,show j+1<j+2 by omega,
      show ¬j+1<j by omega,show j+1≠j by omega]
    <;> omega

theorem inner (w : West j g) (h : Computes x j m g) :
    m.testBit 3=m.testBit 5 := by
  let a := pair x j true
  have y : a (j+1-1)=true := by simp [a,pair]
  have z (p : Int) : Same (wave a (j+1) p) x j := by
    intro i l;rw [untouched _ _ _ i (by omega)];exact if_pos l
  refine equal w h (z 0) (z 1) (fun t i l => shield y t i (by omega)) ?_ ?_
  all_goals simp [code,wave,a,pair,show j<j+1 by omega,show ¬j+2<j+1 by omega,
    show j+2-(j+1)=1 by omega]

theorem guard (w : West j g) (h : Computes x j m g) :
    m.testBit 1=m.testBit (if x (j-1) then 2 else 3) := by
  cases e : x (j-1)
  · have z (b : Bool) : Same (late x j b) x j := by
      intro i l
      rw [lateOld _ _ _ _ (by omega),mark,if_pos l]
    refine equal w h (z false) (z true) (vanishes e) ?_ ?_
    all_goals
      simp [code,late,wave,mark,show j<j+1 by omega,show ¬j+1<j by omega,
        show ¬j+2<j by omega,show j+1≠j by omega,show j+2≠j by omega,
        show ¬j+2<j+1 by omega,show j+2-(j+1)=1 by omega]
  refine equal w h (untouched x j 0) (untouched x j 1) (shield e) ?_ ?_
  all_goals simp [code,wave,show ¬j+1<j by omega,show ¬j+2<j by omega,
    show j+1-j=1 by omega,show j+2-j=2 by omega]

theorem necessary (w : West j g) (h : Computes x j m g) :
    allowed (x (j-1)) m=true := by
  simp only [allowed,Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨⟨masked w h false,masked w h true⟩,inner w h⟩,guard w h⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Triple
