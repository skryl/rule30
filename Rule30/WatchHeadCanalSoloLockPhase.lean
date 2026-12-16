import Rule30.WatchHeadCanalWelcomeResult

/-! The location and plate phase of the first discrepancy are
unique even if the row beyond that point is unconstrained. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Lock
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 5500

structure Departure (x : Row) (j s : Int) : Prop where
  west : ∀i<j,x i=Steer.wall s i
  start : x j≠Steer.wall s j

def AtPhase (x : Row) (p : Int) := ∃j s,Departure x j s ∧ (j-s)%137=p

private theorem primitive : ∀r : Fin 137,
    (∀i : Fin 7,Steer.base (↑i.val-53-↑r.val)=Steer.base (↑i.val-53)) → r.val=0 := by
  decide +kernel

variable {x : Row} {i j s t p q : Int}

theorem phase (a : Departure x i s) (b : Departure x j t) : (s-t)%137=0 := by
  have g : ((s-t)%137).toNat=0 := by
    apply primitive ⟨((s-t)%137).toNat,by omega⟩
    intro k
    let u := min i j
    let w := u-137+((t+↑k.val-53-u)%137)
    have v : Steer.wall s w=Steer.wall t w :=
      (a.west w (by unfold w u;omega)).symm.trans (b.west w (by unfold w u;omega))
    unfold Steer.wall Steer.base at v
    unfold Steer.base
    have e : (↑k.val-53-↑((s-t)%137).toNat)%137=(w-s)%137 := by unfold w;omega
    have f : (↑k.val-53:Int)%137=(w-t)%137 := by unfold w;omega
    rw [e,f]
    exact v
  omega

theorem same (a : Departure x i s) (b : Departure x j t) : i=j := by
  have g := phase a b
  have eq : Steer.wall s=Steer.wall t := by
    funext k
    unfold Steer.wall Steer.base;congr 2;omega
  rcases Int.lt_trichotomy i j with l|l|l
  · exact False.elim (a.start ((b.west i l).trans (congrFun eq.symm _)))
  · exact l
  exact False.elim (b.start ((a.west j l).trans (congrFun eq _)))

theorem AtPhase.unique (a : AtPhase x p) (b : AtPhase x q) : p=q := by
  obtain ⟨i,s,h,e⟩ := a
  obtain ⟨j,t,g,f⟩ := b
  have v := phase h g
  have u := same h g
  omega

theorem prepared {b : Bool} (h : Gate.Ready x j b) :
    Departure x (j-32) (j+116) := by
  refine ⟨h.lower,?_⟩
  have z := h.patch 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at z
  rw [←z,Steer.wall,show j-32-(j+116)= -148 by omega]
  decide

theorem gate {b : Bool} (h : Gate.Ready x j b) : AtPhase x 126 :=
  ⟨_,_,prepared h,by omega⟩

theorem received (h : Welcome.Hit x j) : AtPhase x 71 := by
  refine ⟨j,j+66,⟨h.lower,?_⟩,by omega⟩
  have z := h.flag 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at z
  rw [←z,Steer.wall,show j-(j+66)= -66 by omega]
  decide

theorem marker {b : Bool} (h : Present x j b) : Departure x j j := ⟨h.below,h.first.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Lock
