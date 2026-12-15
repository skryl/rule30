import Rule30.CompassBellApertureSevenSoundPortBit

/-! The sensitive limit is explicit. Both edges of a one-bit
experiment can use finite eastern data followed by zeros. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port
open Rotor.Front.Pair.Compass.Queue.Tower (trial)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry renaming flip → flipCell
open Canal.Compare (origin intact)
open Canal (Lower)

def stop (m : Nat) := Canal.lay (origin (m+1)) 0 36
def start (m : Nat) := flipCell (stop m) (marker m)
def Blank (x : Row) (p : Int) := ∀i>p,x i=false

theorem agrees (m : Nat) : West Canal.Compare.base (stop m) (origin (m+1)) := by
  intro i l
  obtain ⟨a,rfl⟩ : ∃a : Nat,i=origin (m+1)-↑a := ⟨(origin (m+1)-i).toNat,by omega⟩
  rw [intact,stop,Canal.lower]

theorem admits (m : Nat) : West (defect m) (start m) (origin m+92) := by
  intro i l
  rw [start,defect,flipCell,flipCell,trial,trial,
    agrees _ _ (by unfold origin at *;omega : i≤origin (m+1)),
    agrees _ _ (by unfold marker origin;omega : marker m≤origin (m+1))]

theorem emptyTail (m : Nat) :
    Blank (stop m) (origin (m+1)+6) ∧ Blank (start m) (origin (m+1)+6) := by
  have h : Blank (stop m) (origin (m+1)+6) := by
    intro i l
    rw [stop,Canal.lay,if_neg (by omega)]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 36<2^6)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  exact ⟨h,fun i l => by rw [start,flipCell,trial,if_neg (by unfold marker origin at *;omega),h i l]⟩

theorem locks (m : Nat) {x : Row} (p : West (stop m) x (origin (m+1)+11)) :
    Armed x ∧ Rings x := by
  have h : Canal.Locked (stop m) (origin (m+1)) 0 := by
    refine ⟨Canal.lower _ _ _,36,by decide,?_⟩
    intro i _
    exact (Canal.upper _ _ _ _).symm
  have a := h.protect (y:=x) 0 p
  have b := ((agrees m).trans (p.trim (by omega))).trim
    (show 0≤origin (m+1) by unfold origin;omega)
  have l := b.copy ordinaryWall.1.1
  have u : ¬Watched.alarm.eventually x := by
    apply Canal.absent (n:=13*(m+1))
    rw [show Canal.site (13*(m+1))=origin (m+1) by unfold origin Canal.site;omega]
    exact a.forever
  exact ⟨⟨l,fun i _ e => u ⟨i,e⟩⟩,quiet l u⟩

theorem changed (m : Nat) (i : Int) : (stop m i≠start m i ↔ i=marker m) := by
  by_cases a : i=marker m <;> simp [start,flipCell,trial,a]

theorem sensitive (m : Nat) :
    let b := origin m+18
    let c := origin (m+1)+6
    West Canal.Compare.base (stop m) b ∧
    West Canal.Compare.base (start m) b ∧
    (∀i,stop m i≠start m i ↔ i=marker m) ∧
    Blank (stop m) c ∧ Blank (start m) c ∧
    Rings (stop m) ∧ Break (start m) (date m) ∧ Break (defect m) (date m) := by
  exact ⟨(agrees m).trim (by unfold origin;omega),(unchanged m).trans ((admits m).trim (by omega)),
    changed m,(emptyTail m).1,(emptyTail m).2,(locks m (fun _ _ => rfl)).2,
    (report (admits m)).2.2,(report (m:=m) (x:=defect m) (fun _ _ => rfl)).2.2⟩

theorem boundary (n : Nat) :
    Rings Canal.Compare.base ∧ ∃p : Int,↑n<p ∧
      ∃x y b,West Canal.Compare.base x n ∧ West Canal.Compare.base y n ∧
        Blank x b ∧ Blank y b ∧ y=flipCell x p ∧
        Rings x ∧ Break y (date n) ∧ Break (flipCell Canal.Compare.base p) (date n) := by
  obtain ⟨a,b,_,c,d,e,f,g⟩ := sensitive n
  exact ⟨ordinaryWall.2.1,marker n,by unfold marker origin;omega,_,_,_,
    a.trim (by unfold origin;omega),b.trim (by unfold origin;omega),c,d,rfl,e,f,g⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Port
