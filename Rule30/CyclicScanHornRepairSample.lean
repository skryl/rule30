import Rule30.CyclicScanHornRepairWrite

/-! Every launch, including the one in the edited instruction, has the common ten-site quiet interval and a certified 9501-tick signal. Only the fixed fifth command of each pop can signal. -/
namespace Rule30.CyclicScan.HornRepair
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine hiding yes blank
open Rotor.Front.Pair.Compass.Siren (flag Burst)
open Key Mode Edit Test
set_option Elab.async false

def lights (p : Nat) (s : Test) (n : Nat) := n%7=4 ∧ push p s (n/7)=flag

theorem silent (q r : Key) (d : Nat) (h : d<7) (u : d≠4) :
    cost (command q r d).pre<5 := by
  rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=5 ∨ d=6 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl
  · rw [command];decide
  · rw [command];decide
  · rw [command];decide
  · rw [command];decide
  · exact (screened q r).1
  · exact (screened q r).2

variable {x : Row} {p : Nat} {s : Test}

theorem attending (g : Ready x p (sourceBit s)) (n : Nat) (h : n%7≠3) :
    ∃i,Aligned (stage x p s n) (script p) n i := by
  let k := n/7
  have f := here (s:=s) g k
  by_cases u : n%7<3
  · have a := Aligned.after f (n%7)
    rw [←entry x p s k _ u] at a
    rw [show n=7*k+n%7 by unfold k;omega]
    exact ⟨_,a⟩
  have a := f.left.after (n%7-4)
  rw [←exit x p s k _ (by omega)] at a
  rw [show 7*k+4+(n%7-4)=n by unfold k;omega] at a
  exact ⟨_,a⟩

theorem watch (g : Ready x p (sourceBit s)) (n : Nat) :
    ∃i,Flying (stage x p s n) (supply (script p) (n+1)) (script p n) i ∧
       (active (script p n) i ↔ lights p s n) := by
  by_cases z : n%7=4
  · obtain ⟨k,rfl⟩ := (show ∃k,n=7*k+4 from ⟨n/7,by omega⟩)
    refine ⟨_,flying ((here (s:=s) g k).left.ready),?_⟩
    rw [lights,lookup _ _ _ (by decide),show (7*k+4)/7=k by omega,and_iff_right z]
    exact (crossing p k s).2
  have b (i : Phase) : active (script p n) i ↔ lights p s n := by
    have l : cost (script p n).pre<5 := silent _ _ _ (by omega) z
    exact iff_of_false (fun f => (Nat.ne_of_lt l) f.1) (fun f => z f.1)
  by_cases v : n%7=3
  · obtain ⟨k,rfl⟩ := (show ∃k,n=7*k+3 from ⟨n/7,by omega⟩)
    refine ⟨passing p s k,?_,b _⟩
    rw [lookup _ _ _ (by decide)]
    exact (here (s:=s) g k).fly
  obtain ⟨i,h⟩ := attending (s:=s) g n v
  exact ⟨i,flying h.ready,b i⟩

theorem silentGap (g : Ready x p (sourceBit s)) (n : Nat) (u : Fin 10) :
    picture x p s (period*n+(700+u.val)) sensor=false := by
  obtain ⟨i,h,_⟩ := watch (s:=s) g n
  rw [between _ _ _ _ _ (by unfold period;omega)]
  exact h.quiet _ (by omega) (by omega)

theorem samples (g : Ready x p (sourceBit s)) (n : Nat) :
    ∃i,(active (script p n) i ↔ lights p s n) ∧ ∀u,u≤9500 →
      picture x p s (anchor n+u) sensor=heard (script p n) i u := by
  obtain ⟨i,h,r⟩ := watch (s:=s) g n
  refine ⟨i,r,?_⟩
  intro u l
  rw [anchor,Nat.add_assoc,between _ _ _ _ _ (by unfold period;omega)]
  exact h.listen _ l

theorem flash (g : Ready x p (sourceBit s)) (n : Nat) (l : lights p s n) :
    detector.fires (picture x p s (anchor n)) := by
  obtain ⟨k,rfl⟩ := (show ∃k,n=7*k+4 from ⟨n/7,by have := l.1;omega⟩)
  rw [anchor,between _ _ _ _ _ (by unfold period;omega)]
  apply emitted (here (s:=s) g k).left.ready
  rw [lookup _ _ _ (by decide)]
  have h := l.2
  rw [show (7*k+4)/7=k by omega] at h
  exact (crossing p k s).2.mpr h

end Rule30.CyclicScan.HornRepair
