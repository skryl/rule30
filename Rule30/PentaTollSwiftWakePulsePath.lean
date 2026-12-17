import Rule30.PentaTollSwiftWakePulseBudget

/-!
The path floor(log₂ t) − t uses only the date. At every doubled
column its same four adjacent readings detect every rising and
falling pulse during the whole visit. These are positive
observations. The same words may occur at other columns too.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Pulse
open Carrier ZeroReturn Ring
set_option Elab.async false
set_option maxHeartbeats 2200000

def probe (z : Row) (t : Nat) (v : Bool) :=
  z (path t-2)=true ∧ z (path t-1)=false ∧ z (path t)=v ∧ z (path t+1)=true

variable {x : Row} {c : State} (b : Bank x c) {i d t : Nat}

def Visit (d i t : Nat) := epoch b d i≤t ∧ t<2*epoch b d i

theorem reading (g : Budget c) (a : Visit b d i t) (j : Int) :
    run (move x d) t (path t+j)=ray x t ((b.cell i).site+j) := by
  have p := (early b g d i).1
  have q := locate (j:=↑d+(b.cell i).site) (by omega) a.1 a.2
  rw [q,shift,ray,show ↑d+(b.cell i).site-↑t+j-↑d=(b.cell i).site+j-↑t by omega]

theorem exact (g : Budget c) (a : Visit b d i t) (v : Bool) :
    probe (run (move x d) t) t v ↔ b.drive i t=true ∧ b.read i t=v := by
  have l := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (early b g d i).2) a.1
  have z : ray x t ((b.cell i).site-1)=false :=
    (b.exact _).1.1 t (by unfold ready at l;omega)
  have r (j : Int) := reading b g a j
  have q := r 0
  rw [Int.add_zero,Int.add_zero] at q
  rw [probe,q,r 1,rail b l,show path t-1=path t+(-1) by omega,r (-1),
    show (b.cell i).site+(-1)=(b.cell i).site-1 by omega,z,
    show path t-2=path t+(-2) by omega,r (-2)]
  simp [Bank.drive,Bank.read,show (b.cell i).site+(-2)=(b.cell i).site-2 by omega]

theorem toggle (g : Budget c) (a : Visit b d i t) (v : Bool)
    (h : probe (run (move x d) t) t v) (r : t+1<2*epoch b d i) :
    run (move x d) (t+1) (path (t+1))=(!v) := by
  obtain ⟨w,e⟩ := (exact b g a v).mp h
  have l := (early b g d i).2
  have f : (b.cell i).tick≤t := by unfold ready at l;have := a.1;omega
  have p := reading b g (show Visit b d i (t+1) from ⟨Nat.le.step a.1,r⟩) 0
  rw [Int.add_zero,Int.add_zero] at p
  rw [p]
  change b.read i (t+1)=_
  rw [b.update _ _ f,w,e]
  simp

theorem again (g : Budget c) (d i : Nat) (v : Bool) (s : Nat)
    (l : epoch b d i≤s) (q : s+2*gap i<2*epoch b d i) :
    ∃ t,s≤t ∧ t<s+2*gap i ∧ Visit b d i t ∧
      probe (run (move x d) t) t v ∧ run (move x d) (t+1) (path (t+1))=(!v) := by
  have a := (early b g d i).2
  have p : (b.cell i).tick≤s := by unfold ready at a;omega
  obtain ⟨t,e,h,w,k⟩ := both b p v
  rw [double] at h
  have u : Visit b d i t := ⟨by omega,by omega⟩
  have z := (exact b g u v).mpr ⟨w,k⟩
  exact ⟨t,e,by omega,u,z,toggle b g u _ z (by omega)⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Pulse
