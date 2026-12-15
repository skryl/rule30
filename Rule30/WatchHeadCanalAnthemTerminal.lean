import Rule30.WatchHeadCanalAnthemFree

/-! One packet suffices. Even replacing the eastern continuation
independently on every tick from the next launch onward cannot
change the first alarm on a positive or create one on a negative. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Anthem
open Watched.Control.Seven.Edge Sound

variable {n : Nat} {u : Choices} {y : Nat → Row}

private theorem closed (l : u≠allHigh) (n : Nat) :
    Locked (path n u 1547) (site n) 1547 := by
  have a := (reject n u l).2
  have b := bound u
  have z : Locked (run (run (lastRow n u) (lock u-254)) (1547-lock u))
      (site n) (lock u+(1547-lock u)) := a.protect _ (fun _ _ => rfl)
  rw [←run_add,show lock u-254+(1547-lock u)=1547-254 by omega,
    Nat.add_sub_cancel' b.2] at z
  exact z

namespace Free
variable (g : Free n u y)
include g

theorem sealed (l : u≠allHigh) (i : Nat) :
    Locked (y (1547+i)) (site n) (1547+i) := by
  induction i with
  | zero =>
    apply (closed l n).protect 0
    intro i e
    exact (g.agrees 1547 i (by omega)).symm
  | succ i ih =>
    rw [←Nat.add_assoc]
    apply ih.protect 1
    intro j e
    exact (g.update _ (by omega) _ (by omega)).symm

theorem silent (l : u≠allHigh) : Prime.Wire.regular n y := by
  intro t
  apply Sound.normal
  have a : Lower (y t) (site n) t := by
    by_cases e : t<1547
    · intro i
      rw [g.agrees _ _ (by omega),stays n u l]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
    exact (g.sealed l j).1
  simpa only [site,Int.sub_self] using Fork.westward a n

theorem delivered (h : u=allHigh) :
    (∀i<stamp n,¬hit (y i) 0) ∧ Pulse (y (stamp n)) 0 := by
  subst u
  have p : Pulse (y 1441) (site n) := by
    apply (packet n).2.copy
    intro i l
    rw [g.agrees _ _ (by omega),genuine]
  have r := g.carries (by decide : 1038≤1441) (Int.le_refl _) p n
  rw [show site n-41*↑n=0 by unfold site;omega] at r
  refine ⟨?_,r.2⟩
  intro t l
  by_cases e : t<1441
  · have a : 0≤site n := by unfold site;omega
    rw [hit,g.agrees _ _ (by omega),g.agrees _ _ (by omega),genuine]
    exact fun z => (first n).2 t l ((atZero _).mpr z)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  exact r.1 j (by unfold stamp at l;omega)

theorem intact (h : u=allHigh) (t : Nat) (l : t≤stamp n) : Lower (y t) 0 (t+n) := by
  have a : 0≤site n := by unfold site;omega
  induction t with
  | zero =>
    rw [g.earlier _ (by decide),h,genuine]
    exact before n 0 (by omega)
  | succ i ih =>
    intro j
    by_cases z : i<1038
    · rw [g.agrees _ _ (by omega),h,genuine]
      exact before n _ l _
    rw [g.update _ (by omega) _ (by omega),show i+1+n=i+n+1 by omega]
    exact ((ih (by omega)).next ((g.delivered h).1 i (by omega))) j

theorem broken (h : u=allHigh) : Prime.Wire.Broken n y (stamp n+1) := by
  have a : 0≤site n := by unfold site;omega
  have l : 1038≤stamp n := by unfold stamp;omega
  refine ⟨by omega,fun i z => Sound.normal (g.intact h _ (by omega)),(Anthem.broken n).expected,?_⟩
  rw [face,g.update _ l _ (by omega),g.update _ l _ (by omega),
    g.update _ l _ (by omega),g.update _ l _ (by omega)]
  exact disturbed (g.intact h _ (by omega)) ((atZero _).mpr (g.delivered h).2.now)
    (by unfold stamp;omega)

end Free

theorem autonomous (n : Nat) (u : Choices) (east : Nat → Row) :
    let y := extended n u east
    (∀k,4≤k → ∀j,j≤k+(word k).length →
      let t := 2*age k
      let i := (sender n true).tap j+↑t
      y t i=east t i) ∧
    (u=allHigh → Prime.Wire.Broken n y (stamp n+1)) ∧
    (u≠allHigh → Prime.Wire.regular n y) := by
  have a := extension n u east
  refine ⟨?_,a.1.broken,a.1.silent⟩
  intro k h j l
  exact a.2 _ (outside n k j h l).1 _ (outside n k j h l).2

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Anthem
