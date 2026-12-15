import Rule30.DoubleTapeProbePanel

/-! The phases 7 modulo 8 expose the incoming marker to all three
higher taps. The eight layouts are on the same clock trajectory. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Seven
open Ruler
set_option Elab.async false

def phase (m : Nat) := 7+8*m
def low (m : Nat) := decide (m%2=1)
def mid (m : Nat) := decide (m/2%2=1)
def top (m : Nat) := mid m ^^ decide (m/4%2=1)
def bits (u v w : Bool) := 32000+8*(!u).toNat+32*u.toNat+2*v.toNat+w.toNat
def head (m : Nat) := bits (low m) (mid m) (top m)
def Ready (x : Row) (m n : Nat) := Stored x false n ∧ Fits x (-17) 15 (head m)
def make (m n : Nat) (y : Row) := install (phase m) n 2 y

variable {x y : Row} {m n i : Nat}

private theorem repeated (a s : Nat) (j : Int) (lo : -17≤j) :
    age (a+64*s) j=age a j := by
  have t : tap 3<tap 2 := rays.lower 2
  rw [tap.concrete.2.2] at t
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,show 64=radix 3 by rfl,
      (toggle _ 3).2 j (by omega)]
    exact ih

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem checked (m : Fin 8) (j : Fin 15) :
    Columns.read (phase m.val) j.val=(head m.val).testBit j.val := by
  decide +revert +kernel

theorem head.cycle (m : Nat) : head (m%8)=head m := by
  have a : low (m%8)=low m := by simp only [low];apply decide_eq_decide.mpr;omega
  have b : mid (m%8)=mid m := by simp only [mid];apply decide_eq_decide.mpr;omega
  have c : (m%8)/4%2=m/4%2 := by omega
  rw [head,head,a,b,top,top,b,c]

theorem pattern (m : Nat) : Fits (age (phase m)) (-17) 15 (head m) := by
  intro j hj
  have h := (Columns.read.correct (phase (m%8)) j hj).trans
    (checked ⟨m%8,by omega⟩ ⟨j,hj⟩)
  dsimp only at h
  rw [head.cycle] at h
  rw [show phase m=phase (m%8)+64*(m/8) by unfold phase;omega,
    repeated _ _ _ (by omega)]
  exact h

theorem ofLive (h : Live x (phase m) n) : Ready x m n := by
  refine ⟨h.stored,?_⟩
  intro j hj
  rw [h.west _ (by omega)]
  exact pattern _ _ hj

theorem make.ready (m n : Nat) (y : Row) : Ready (make m n y) m n := by
  refine ⟨(install.band _ _ _ _).stored,?_⟩
  intro i hi
  rw [make,install,if_pos (by rw [tap.concrete.2.2];omega),load,if_pos (by omega)]
  exact pattern _ _ hi

theorem Ready.raw (h : Ready x m n) :
    x (-12)=low m ∧ x (-16)=mid m ∧ x (-17)=top m := by
  have e : ∀ u v w, (bits u v w).testBit 5=u ∧
      (bits u v w).testBit 1=v ∧ (bits u v w).testBit 0=w := by decide
  exact ⟨(h.2 5 (by decide)).trans (e _ _ _).1,(h.2 1 (by decide)).trans (e _ _ _).2.1,
    (h.2 0 (by decide)).trans (e _ _ _).2.2⟩

theorem Ready.same (h : Ready x m n) (e : ∀ j≥(-17:Int), y j=x j) : Ready y m n :=
  ⟨h.1.same (fun _ _ => e _ (by omega)),fun i hi => (e _ (by omega)).trans (h.2 _ hi)⟩

theorem Ready.now (h : Ready x m n) (j : Int) (lo : -17≤j) :
    clearEast x j=age (phase m) j := by
  rw [clearEast]
  by_cases z : -2≤j
  · rw [age.east _ _ z,seed]
    split
    · have d := h.1.1 (j+2).toNat (by omega)
      rwa [show (-2:Int)+↑(j+2).toNat=j by omega] at d
    rfl
  rw [if_pos (by omega)]
  have v := (h.2 (j+17).toNat (by omega)).trans (pattern _ _ (by omega)).symm
  rwa [show (-17:Int)+↑(j+17).toNat=j by omega] at v

theorem Ready.advance (h : Ready x m n) (le : 8*i≤n) :
    Ready (frame x (duration (8*i))) (m+i) (n-8*i) := by
  refine ⟨h.1.advance le,?_⟩
  intro j hj
  rw [h.1.west le _ (Nat.le_refl _) _ (by omega),
    Ruler.same h.now _ _ (by omega),age.add,
    show phase m+8*i=phase (m+i) by unfold phase;omega]
  exact pattern _ _ hj

theorem Ready.step (h : Ready x m (n+24)) :
    Ready (frame x 1551360) (m+3) n := by
  have v := h.advance (i:=3) (by omega)
  rwa [show n+24-8*3=n by omega] at v

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Seven
