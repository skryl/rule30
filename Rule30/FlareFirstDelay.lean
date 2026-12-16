import Rule30.FlareFirstCone

/-! At the same place and time, a travelling wave yields an alarm whereas
an armed contact has to wait at least one more period of eleven ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.First
open Center.Reverse (word short)

def Timed (x y : Row) (t : Nat) :=
  first x t ∧ ∀ u : Nat, u<t+11 → ¬lit (run y u)

variable {x y : Row} {a p : Int} {r n i : Nat}

theorem waiting (h : Armed y (site n)) (l : i<flightTime n+11) :
    ¬lit (run y i) := by
  intro hit
  have v := h.detector.mp (show rings y from ⟨i,hit⟩)
  obtain ⟨j,g⟩ := earliest v
  have k : j≠0 := by
    intro e
    have b := g.1
    rw [e] at b
    exact b h.2
  exact (h.report g).2 i (by omega) hit

theorem before (b : Base x a p) (g : Aligned a p) (l : ↑i+2≤a) :
    ¬lit (run x i) := by
  have v : Base (run x i) (a-i) (p+38*↑i) := (cone b rfl i).1
  exact v.quiet (by omega) (by unfold Aligned at g;omega)

theorem sooner (h : Base x a p) (h' : Base y a p) (g : Aligned a p)
    (l : ↑r+2≤a) (v : Wave (run x r) (site n) 0) (u : Armed (run y r) (site n)) :
    Timed x y (r+flightTime n) := by
  have w := v.signal (Nat.zero_le _)
  rw [Nat.sub_zero] at w
  refine ⟨first.shift w (fun j hj => before h g (by omega)),?_⟩
  intro j hj
  by_cases d : j<r
  · exact before h' g (by omega)
  rw [show j=r+(j-r) by omega,run_add]
  exact waiting u (by omega)

def switching (p : Int) (w r n : Nat) :=
  decide (w<64 ∧ w.testBit 0≠bit p ∧ r≤54 ∧ n≤39 ∧ (p+38*↑r+↑n)%143=47) &&
  seek true (p+38*↑r) (chase p w r) n &&
  seek false (p+38*↑r) (chase p (w ^^^ 2) r) n

theorem discriminate {w : Nat} (h : Base x a p) (h' : Base y a p)
    (g : Aligned a p) (l : 56≤a) (u : word x a 44=w) (v : word y a 44=w ^^^ 2)
    (s : switching p w r n=true) :
    Timed x y (r+2*(a-r+n).toNat) := by
  simp only [switching,Bool.and_eq_true,decide_eq_true_eq] at s
  have q := terminal h u s.1.1.2.2.2.1 s.1.2
  have b := terminal h' v s.1.1.2.2.2.1 s.2
  let m := (a-r+n-9).toNat/13
  have e : a-r+n=site m := by
    unfold site m
    unfold Aligned at g
    omega
  rw [e] at q b
  rw [show 2*(a-r+n).toNat=flightTime m by unfold site at e;unfold flightTime;omega]
  exact sooner h h' g (by omega) q b

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.First
