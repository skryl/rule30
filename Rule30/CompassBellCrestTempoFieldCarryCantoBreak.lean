import Rule30.CompassBellCrestTempoFieldCarryCantoLoss

/-! All-tick detection of the unique oscillator break caused by either single intervention, including rejections during initialization and every prior write. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Canto
open Pulse (Word)
open Recur
open Rule30.HiddenTile
open Fir (view)
open Alto (beat origin)


variable {r : Nat → Row} {n t u k : Nat} {s : Bool}

theorem later (h : Alto.Covered r n s) (l : Recur.anchor n+69≤t) : ¬loss r t := by
  intro g
  apply h.2.quiet (t:=t-14) (by omega)
  rw [Alto.diff,Nat.sub_add_cancel (by omega)]
  exact Ne.symm g

theorem intact (h : Alto.Covered r n s) (t : Nat) : ¬broken r t := by
  rintro ⟨a,b,c⟩
  have p : t<Recur.anchor n+69 := Nat.lt_of_not_le (fun l => later h l b)
  obtain ⟨j,e,f,g⟩ := h.dense (t:=t-period-14) (by omega)
  apply c (j+14) (by omega) (by omega)
  rw [loss,Nat.add_sub_cancel]
  exact Ne.symm g

theorem between (h : Alto.Covered r n true) (k : Nat) (e : Bool)
    (l : t<day n k+lag e) :
    loss (cut r (day n k) e) t ↔ loss r t := by
  rw [loss,same h k e l,same h k e (by omega)]
  rfl

theorem change (h : Alto.Covered r n true) (k : Nat) (e : Bool) :
    broken (cut r (day n k) e) (day n k+lag e) := by
  have g := rises n k
  unfold origin Alto.window at g
  have f : 1≤lag e := by cases e <;> decide
  refine ⟨by omega,?_,?_⟩
  · have q := Classical.byContradiction (later h (t:=day n k+lag e) (by omega))
    rw [loss,same h k e (t:=day n k+lag e-14) (by omega),←q]
    exact different h k e
  intro i l p
  rw [between h k e p]
  exact later h (by omega)

theorem cold (h : Alto.Covered r n true) (k : Nat) (e : Bool) (l : day n k+4≤t) :
    Ping.atSite (cut r (day n k) e) t=beat false (clock n t) :=
  (quiet h k e l).2.2

theorem settled (h : Alto.Covered r n true) (k : Nat) (e : Bool) (l : day n k+18≤t) :
    ¬loss (cut r (day n k) e) t := by
  have g := rises n k
  unfold origin at g
  rw [loss,cold h k e (by omega),cold h k e (by omega),
    show clock n (t-14)=clock n t by unfold clock Alto.phase;omega]
  simp

theorem exactly (h : Alto.Covered r n true) (k : Nat) (e : Bool) (t : Nat) :
    broken (cut r (day n k) e) t ↔ t=day n k+lag e := by
  constructor
  · rintro ⟨a,b,c⟩
    rcases Nat.lt_trichotomy t (day n k+lag e) with l|l|l
    · apply False.elim
      apply intact h t
      exact ⟨a,(between h k e l).mp b,fun i d f g => c i d f
        ((between h k e (by omega)).mpr g)⟩
    · exact l
    have q : t<day n k+18 := Nat.lt_of_not_le (fun d => settled h k e d b)
    exact False.elim (c _ (by unfold period;omega) l (change h k e).2.1)
  rintro rfl
  exact change h k e

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Canto
