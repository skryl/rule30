import Rule30.CompassBellApertureSevenSoundPortLive
import Rule30.WatchHeadCanalCompareUnique

/-! One remote initial bit against a fully periodic medium. The first
break is independent of every site farther east than a fixed margin.
The medium itself is a permanently quiet sensitive limit. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port
open Rotor.Front.Pair.Compass.Queue.Tower (trial)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry renaming flip → flipCell
open Canal (Lower)
open Canal.Compare (origin slab intact drift)

def West (x y : Row) (b : Int) := ∀i≤b,x i=y i
def marker (m : Nat) := origin m+19
def defect (m : Nat) := flipCell Canal.Compare.base (marker m)
def date (m : Nat) := 77+1677*m
def word : Nat := slab ^^^ 2^18

variable {x y : Row} {b : Int} {m t : Nat}

theorem West.move (a : West x y b) (r : Nat) : West (run x r) (run y r) (b-↑r) := by
  intro i l
  induction r generalizing i with
  | zero => exact a _ (by omega)
  | succ r ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem West.trans {z : Row} (a : West x y b) (e : West y z b) : West x z b :=
  fun i l => (a i l).trans (e i l)

theorem West.symm (a : West x y b) : West y x b := fun i l => (a i l).symm

theorem West.trim {c : Int} (a : West x y b) (l : c≤b) : West x y c :=
  fun i u => a i (by omega)

theorem West.copy (a : West x y b) (h : Lower x b t) : Lower y b t :=
  fun i => (a _ (by omega)).symm.trans (h i)

theorem West.trace {k : Nat} (a : West x y (b+↑k)) (h : Canal.trace x b t k) :
    Canal.trace y b t k := by
  refine ⟨?_,((a.move k).trim (by omega)).copy h.2⟩
  intro i l
  have f := a.move i
  refine ⟨(f.trim (by omega)).copy (h.1 i l).1,?_⟩
  rw [Canal.hit,←f _ (by omega),←f _ (by omega)]
  exact (h.1 i l).2

theorem restored (k t : Nat) : Lower (run Canal.Compare.base t) (origin k) t := by
  induction t generalizing k with
  | zero => exact intact k
  | succ t ih =>
    have e := (ih (k+1)).far 12
    rw [show origin (k+1)-41*↑(12+1:Nat)=origin k by unfold origin;omega] at e
    exact (ih k).next e

theorem wall (t : Nat) : Lower (run Canal.Compare.base t) 0 t := restored 0 t

theorem ordinaryWall : Armed Canal.Compare.base ∧ Rings Canal.Compare.base ∧ run Canal.Compare.base 13=Canal.Compare.base := by
  have d : ∀i,¬Watched.alarm.fires (run Canal.Compare.base i) := by
    intro i e
    have a := inverted (wall i) e
    have g := (wall (i+1)).current.symm.trans a.1
    cases z : Canal.clock (i+1) <;> simp [z] at g
  refine ⟨⟨intact 0,fun i _ => d i⟩,fun i => normal (wall i),?_⟩
  funext i
  rw [drift,Canal.Compare.base,Canal.Compare.base,
    show (i-41*↑(13:Nat)-1)%533=(i-1)%533 by omega]

theorem unchanged (m : Nat) : West Canal.Compare.base (defect m) (origin m+18) := by
  intro i l
  rw [defect,flipCell,trial,if_neg (by unfold marker;omega)]

private theorem input (m : Nat) : West (Canal.lay (origin m) 0 word) (defect m) (origin m+92) := by
  intro i l
  by_cases v : i≤origin m
  · rw [←unchanged m i (by omega)]
    obtain ⟨k,rfl⟩ : ∃k : Nat,i=origin m-↑k := ⟨(origin m-i).toNat,by omega⟩
    rw [Canal.lower,intact]
  obtain ⟨k,rfl⟩ : ∃k : Nat,i=origin m+1+↑k := ⟨(i-origin m-1).toNat,by omega⟩
  have r (j : Nat) (u : j<533) : Canal.Compare.base (origin m+1+↑j)=slab.testBit j := by
    rw [Canal.Compare.base,show ((origin m+1+↑j-1)%533).toNat=j by unfold origin;omega]
  rw [Canal.upper,defect,flipCell,trial,marker,r _ (by omega),
    show origin m+19=origin m+1+↑(18:Nat) by omega,r 18 (by decide)]
  simp only [show origin m+1+↑k=origin m+1+↑(18:Nat) ↔ k=18 by omega]
  have z : ∀j : Fin 92,word.testBit j.val=
      if j.val=18 then !(slab.testBit 18) else slab.testBit j.val := by decide +kernel
  exact z ⟨k,by omega⟩

theorem originate (p : West (defect m) x (origin m+92)) :
    Canal.trace x (origin m) 0 76 ∧ Canal.Pulse (run x 76) (origin m) := by
  have a : Canal.inspect Canal.sends 76 0 word=true := by decide +kernel
  obtain ⟨l,k⟩ := Canal.signal a (origin m)
  have e := (input m).trans p
  exact ⟨(e.trim (by omega)).trace l,k.copy ((e.move 76).trim (by omega))⟩

theorem through (p : West (defect m) x (origin m+92)) {j : Nat} (l : j≤m) :
    Canal.Pulse (run x (76+1677*(m-j))) (origin j) := by
  obtain ⟨s,u⟩ := originate p
  have b := (Canal.deliver s u (13*(m-j))).2
  rwa [show origin m-41*↑(13*(m-j):Nat)=origin j by unfold origin;omega,
    show 76+129*(13*(m-j))=76+1677*(m-j) by omega] at b

theorem report (p : West (defect m) x (origin m+92)) :
    Armed x ∧ First x (76+1677*m) ∧ Break x (date m) := by
  obtain ⟨s,u⟩ := originate p
  have b := (Canal.deliver s u (13*m)).1
  rw [show origin m-41*↑(13*m:Nat)=0 by unfold origin;omega,
    show 76+129*(13*m)=76+1677*m by omega] at b
  have f : First x (76+1677*m) := ⟨(Canal.atZero _).mpr b.1,
    fun i l d => b.2 i l ((Canal.atZero _).mp d)⟩
  have a := (((unchanged m).trans (p.trim (by omega))).trim
    (show 0≤origin m+18 by unfold origin;omega)).copy ordinaryWall.1.1
  rw [show date m=76+1677*m+1 by unfold date;omega]
  exact ⟨⟨a,fun i l => f.2 i (by omega)⟩,f,failure a f (by omega) (by omega)⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Port
