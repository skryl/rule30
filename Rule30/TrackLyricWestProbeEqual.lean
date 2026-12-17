import Rule30.TrackLyricWestProbeCurrency

/-! For actual compiled runs the delay alone cannot select the next
delay. The counter and every preceding sample have been cleared.
Two equally long blocks of newly arriving pairs demand different replies. -/
namespace Rule30.TrackLyric.West.Probe.Stretch
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Track.Shape (table)
open Rapid.Code (tape)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 1800

def distinct (p : CTS.Program) (w v : Word) :=
  w.length=v.length ∧ ∃k n a b x y,
    observed p w k n a x ∧ observed p v k n b y ∧
    x.length=y.length ∧ a≠b ∧ reply p x≠reply p y

theorem split (P : Word) {w v : Word} (l : w.length=v.length) (e : w≠v) :
    distinct (table P) (Weave.input (false::w)) (Weave.input (false::v)) := by
  have m : (false::w).length=(false::v).length := congrArg Nat.succ l
  have y : (Weave.input (false::w)).length=(Weave.input (false::v)).length := by
    rw [Weave.length,Weave.length,m]
  obtain ⟨u,a,b,c,d,rfl,rfl,g⟩ := Roll.differ l e
  obtain ⟨t,h⟩ := recordAt P u c a
  obtain ⟨r,f⟩ := recordAt P u d b
  rw [List.cons_append] at h f
  rw [←y,←m] at f
  have j : (!a)≠(!b) := by cases a <;> cases b <;> first | contradiction | decide
  refine ⟨y,_,_,_,_,t,r,h,f,h.2.2.1.trans f.2.2.1.symm,j,?_⟩
  rw [h.2.2.2.2.1,f.2.2.2.2.1]
  exact fun e => unequal _ _ _ h.2.1 j (Option.some.inj e)

theorem inputs (b : Two.CM.Table) {x y i j : Nat} (z : x≠i)
    (g : (tape b x y).length=(tape b i j).length) :
    distinct Fixed.source (tape b x y) (tape b i j) := by
  obtain ⟨w,m⟩ := Roll.starts b x y
  obtain ⟨v,n⟩ := Roll.starts b i j
  rw [m,n] at g ⊢
  rw [Weave.length,Weave.length,List.length_cons,List.length_cons] at g
  apply split Fixed.P (by omega)
  intro a
  rw [a] at m
  exact z (Rapid.Code.remove b (m.trans n.symm))

theorem pair (b : Two.CM.Table) (A : Nat) :
    ∃x y i j,A≤x ∧ x<i ∧ i≤A+5 ∧ y≤A+5 ∧ j≤A+5 ∧
      distinct Fixed.source (tape b x y) (tape b i j) := by
  obtain ⟨x,y,i,j,a,l,m,r,q,e,_⟩ := Roll.pair b A
  exact ⟨x,y,i,j,a,l,m,r,q,inputs b (Nat.ne_of_lt l) e⟩

theorem opposite (y : Nat) :
    let b := Two.CM.example3
    ∃j,y≤j ∧ j≤y+1 ∧ distinct Fixed.source (tape b 1 j) (tape b 0 (j+1)) ∧
      accepts Fixed.source (Fixed.encoding.row (tape b 1 j)) ∧
      ¬accepts Fixed.source (Fixed.encoding.row (tape b 0 (j+1))) := by
  obtain ⟨j,l,u,h⟩ := Roll.matched Two.CM.example3 y
  exact ⟨j,l,u,inputs _ Nat.one_ne_zero h.1,
    (fixed _ _).mpr ((Two.CM.example3_result 1 j).mpr (by decide)),
    fun e => Nat.lt_irrefl 0 ((Two.CM.example3_result 0 (j+1)).mp ((fixed _ _).mp e))⟩

theorem necessary (b : Two.CM.Table) (A : Nat)
    (schedule : Nat → Nat → Nat → Nat → Option Nat) :
    ∃x y,A≤x ∧ x≤A+5 ∧ y≤A+5 ∧ ∃k n a z,
      observed Fixed.source (tape b x y) k n a z ∧
      schedule (tape b x y).length k n z.length≠reply Fixed.source z := by
  obtain ⟨x,y,i,j,h,l,m,r,q,e,k,n,a,d,u,v,f,g,len,_,ne⟩ := pair b A
  by_cases s : schedule (tape b x y).length k n u.length=reply Fixed.source u
  · rw [e,len] at s
    exact ⟨i,j,by omega,m,q,_,_,_,_,g,by rw [s];exact ne⟩
  exact ⟨x,y,h,by omega,r,_,_,_,_,f,s⟩

end Rule30.TrackLyric.West.Probe.Stretch
