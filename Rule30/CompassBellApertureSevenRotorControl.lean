import Rule30.CompassBellApertureSevenRotorSource

namespace Rule30.Watched.Control.Seven.Edge.Rotor
open Octo (State)

variable {N k n : Nat}

theorem paired (g : Gate) (a b c : Bool) (cs : List Bool)
    (u : n+2*cs.length+2*k+7≤N) :
    let i := Octo.index a b c
    let y := value i g k (count cs)
    let z := (install N k g).row [a,b,c]
    Trial z (visit i n) (left N n cs) cs y (answer N k (count cs) i) ∧
      Anchor.Transcript (source N k g i) cs y := by
  rw [wired]
  have e := schedule (Octo.index a b c) g cs u
  have v := (bounds (Octo.index a b c)).2.2
  exact ⟨e,Anchor.replay (supported N k g (Octo.index a b c)) (by unfold visit;omega)
    (by unfold visit;omega) (by unfold left;omega) e⟩

theorem countTest (i : State) (k m : Nat) :
    value i (gate false false true) k m=decide (m≠k) ∧
    value i (gate false true false) k m=decide (k≤m) := by
  have a : ∀ s : State,tie (gate false false true) s=false ∧
      tie (gate false true false) s=true := by decide +kernel
  obtain ⟨b,c⟩ := a i
  have d : below (gate false false true)=true := rfl
  have e : below (gate false true false)=false := rfl
  unfold value
  split
  · simp [show m≠k by omega,show k≤m by omega]
  split
  · simp_all
  simp [d,e,show m≠k by omega,show ¬k≤m by omega]

def point (N n : Nat) := site (N-6-n)
def intervene (N n : Nat) (i : State) (s : Row) :=
  flip (run s (visit i n)) (point N n)

theorem defaultResult (g : Gate) (i : State) (h : 9≤N) :
    Result (initial N 1 g i) (below g) (106+70*N) := by
  have a := ordinary (N:=N) (k:=1) i g (by omega)
  rw [show answer N 1 0 i=106+70*N by simp [answer,deadline];omega] at a
  exact a

theorem defaultSource (g : Gate) (i : State) (h : 9≤N) :
    (Anchor.reports (source N 1 g i) ↔ below g=true) ∧
    (below g=false → Anchor.alive (source N 1 g i)) := by
  have e := defaultResult g i h
  refine ⟨(Anchor.exact (supported N 1 g i)).symm.trans (Anchor.answer e),?_⟩
  intro v
  rw [v] at e
  exact Anchor.running (supported N 1 g i) e

theorem single (g : Gate) (i : State) (u : n+11≤N) :
    let z := initial N 1 g i
    (∀ j<visit i n,¬alarm.fires (run z j)) ∧ run z (visit i n) (point N n)=true ∧
      Result (intervene N n i z) (tie g i) (106+70*N-visit i n) := by
  obtain ⟨q,w,v⟩ := schedule (N:=N) (k:=1) (n:=n) i g [true] (by simp;omega)
  have e : left N n [true]=N-6-n := by unfold left;simp;omega
  have b : answer N 1 (count [true]) i=106+70*N := by simp [answer,count,deadline];omega
  rw [e] at w
  rw [e,b] at v
  let y := intervene N n i (initial N 1 g i)
  have a : Gap y 56 (run y 56) := ⟨rfl,w.2.1⟩
  have c : Result (run y 56) (tie g i) (106+70*N-visit i n-56) := v
  refine ⟨q,w.1,?_⟩
  change Result y _ _
  rw [Result] at c ⊢
  split
  · rename_i z
    rw [if_pos z] at c
    have l : 56≤106+70*N-visit i n := by have := (bounds i).2.1;unfold visit;omega
    simpa only [Nat.add_sub_of_le l] using a.completes c
  rename_i z;rw [if_neg z] at c
  exact fun p => c (a.eventual.mp p)

end Rule30.Watched.Control.Seven.Edge.Rotor
