import Rule30.CopperGuardLatticeRow

/-! An admissible path can begin in any of the eleven western
phases. A bounded warmup puts the stationary gate at phase two. -/
namespace Rule30.Copper.GuardLattice
open Coupler.Wicket
open Coupler.Wicket.Dual (Digit cell combine target trace pass)
open Rotor.Front.Pair.Compass.Queue.Flare
set_option maxRecDepth 8192
set_option maxHeartbeats 560000
set_option Elab.async false


variable {α : Type} {g : Graph α} {v w : Nat → α} {x : Row} {a : Int} {o : Nat}

def Fits (g : Graph α) (w : Nat → α) (x : Row) (a : Int) (o : Nat) :=
  Lifts g ∧ Wall g w ∧ ∃v,Walk g.east v ∧ v 0=w o ∧ Matches g v x a o

theorem Fits.next (h : Fits g w x a o) : Fits g w (step x) a (o+1) := by
  obtain ⟨l,r,z,b,d,m⟩ := h
  obtain ⟨y,u,q⟩ := l.next b (d ▸ r.1 o : g.time (z 0) (w (o+1)))
  exact ⟨l,r,y,q.1,u,m.next q (by rw [d,r.2]) (by rw [u,r.2])⟩

theorem Fits.after (h : Fits g w x a o) (t : Nat) : Fits g w (run x t) a (o+t) := by
  induction t with
  | zero => exact h
  | succ _ ih => exact ih.next

theorem Fits.support (h : Fits g w x a o) : Base x a (2+39*↑o) := by
  obtain ⟨_,_,_,_,_,m⟩ := h
  exact m.1

theorem Fits.symbol (h : Fits g w x a o) : Dual.letter (x a) (x (a+1))=target o := by
  obtain ⟨l,r,z,b,c,m⟩ := h
  obtain ⟨_,_,q⟩ := l.next b (c ▸ r.1 o : g.time (z 0) (w (o+1)))
  have u := m.2 0
  have d := m.2 1
  rw [Int.natCast_zero,Int.add_zero] at u
  rw [Int.natCast_one] at d
  rw [u,d,←r.2 o,←c]
  exact q.matching 0

def warm (o : Nat) := (10-o%11+1)%11

theorem Fits.silent (h : Fits g w x a o) :
    Ready (run x (warm o+11)) a ∧ ∀j,¬Low (run x (warm o+11)) a j := by
  let k := (o+10)/11
  have e : o+warm o=11*k := by unfold warm k;omega
  have b := h.after (warm o)
  rw [e] at b
  have u : Base (run x (warm o)) a 2 := b.support.phase (by omega)
  have s (j : Nat) : Compact.Survives (run x (warm o+11)) a (j+1) := by
    rw [run_add]
    apply Dual.read u (n:=11*(j+2)) _ (Nat.le_refl _)
    intro t _
    rw [trace,(b.after t).symbol,Dual.hop]
  exact ⟨(s 0).1,fun j => (s j).2 _ (by omega)⟩

def load (g : Graph α) (v : Nat → α) (a : Int) (o : Nat) : Row :=
  fun i => if i<a then bit (2+39*↑o+(i-a)) else cell (g.code (v (i-a).toNat))

theorem mounted (g : Graph α) (v : Nat → α) (a : Int) (o : Nat) :
    Matches g v (load g v a o) a o := by
  refine ⟨fun _ l => if_pos l,?_⟩
  intro i
  rw [load,if_neg (by omega),show (a+↑i-a).toNat=i by omega]

end Rule30.Copper.GuardLattice
