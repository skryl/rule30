import Rule30.ForwardLoomQuartetWave

/-! The simultaneous local alarm can be read from any start time.
Every positive reports infinitely often. -/
namespace Rule30.ForwardLoom.Quartet
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)

def detects (x : Row) (s : Nat) := ∃u,s≤u ∧ alarm (run x u)
def initial (x : Row) (t : Nat) := alarm (run x t) ∧ ∀u<t,¬alarm (run x u)

variable {x : Row} {s n t b L : Nat}

theorem listen (l : s+47≤t)
    (g : Echo.reading x (-11) t ≠ Echo.reading x (-11) (t+11)) :
    ∃u, s≤u ∧ u≤t+58 ∧ alarm (run x u) := by
  apply Classical.byContradiction
  intro f
  have a : clean x s (t+58) := fun u p q r => f ⟨u,p,q,r⟩
  have w := forced a l (Nat.le_refl _)
  unfold strip at w
  have z (i : Nat) (h : i<11) := congrArg (fun v => v.testBit i) w
  have m := z 0 (by decide)
  have k := z 1 (by decide)
  dsimp only at m k
  rw [word_bit _ _ (by decide),word_bit _ _ (by decide)] at m k
  exact g (Prod.ext m.symm k.symm)

theorem restart (h : Armed x (site n)) (s : Nat) : detects x s ↔ rings x := by
  constructor
  · rintro ⟨u,_,a⟩
    exact Classical.byContradiction (fun r => early h
      (fun j _ e => r (h.detector.mpr ⟨j,e⟩)) a)
  intro r
  obtain ⟨k,g⟩ := (Echo.restart h (by unfold site;omega : (-11:Int)+1<site n) (s+47)).mpr r
  obtain ⟨u,p,_,a⟩ := listen (s:=s) (by omega) g
  exact ⟨u,p,a⟩

theorem timing (h : Armed x (site n)) :
    initial x t ↔ ∃ b,Rotor.Front.Pair.Compass.Queue.Flare.first x b ∧ t=b+4 := by
  constructor
  · intro a
    have r := (restart h 0).mp ⟨t,Nat.zero_le _,a.1⟩
    obtain ⟨k,e⟩ := earliest (h.detector.mp r)
    have p := h.report e
    have f := first h p
    refine ⟨_,p,?_⟩
    rcases Nat.lt_trichotomy t (11*k+flightTime n+4) with l|l|l
    · exact False.elim (f.2.2 t l a.1)
    · exact l
    exact False.elim (a.2 _ l f.2.1)
  rintro ⟨b,p,rfl⟩
  exact (first h p).2

theorem lag (h : Armed x (site n)) (e : Rotor.Front.Pair.Compass.Queue.Flare.first x (L+2))
    (a : L≤s) : ∃u, s≤u ∧ 2*(u-s)≤s-L+321 ∧ alarm (run x u) := by
  let t := s+47
  let v := t+11
  let m := (v-L+25)/26
  have b : v≤L+26*m ∧ L+26*m≤v+25 := by unfold m v t;omega
  have c : s+58=v := by unfold v t;omega
  obtain ⟨k,_,w,g⟩ := Echo.gap h e (by unfold v;omega : t<v)
    (m:=m) (j:=L+26*m-v) (Nat.add_sub_of_le b.1)
    (i:= -11) (d:=13*m-12) (by omega)
  rw [show v+k=t+k+11 by unfold v;omega] at g
  obtain ⟨u,p,q,z⟩ := listen (s:=s) (by unfold t;omega) g
  exact ⟨u,p,by unfold t at *;omega,z⟩

end Rule30.ForwardLoom.Quartet
