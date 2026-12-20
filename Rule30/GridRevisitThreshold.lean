import Rule30.GridRevisitAdapter

/-!
The number of periods before a pulse arrives is an unbounded counter.
Every literal packet adds its bit. A prescribed number of periods can
be removed if available. At the comparison tick the first raw cell
reports whether any periods remain.
-/
namespace Rule30.Grid.Revisit.Threshold
open HiddenTile Pace
open Ruler (frame)
open Buffer (idlePair Signal)

def Delay (x : Row) (j : Int) (n : Nat) :=
  (∀t, t<17*n → Strip (frame x t) j 2 (idlePair t)) ∧
  seam.On (frame x (17*n)) j

variable {x : Row} {j : Int} {b : Bool} {d k t : Nat} {w : List Bool}

theorem start (h : Signal x j b) : Delay x j b.toNat := h

theorem Delay.shift (h : Delay x j d) (l : k≤d) :
    Delay (frame x (17*k)) j (d-k) := by
  constructor
  · intro r u
    rw [←Ruler.add]
    have p := h.1 (17*k+r) (by omega)
    unfold idlePair clock at *
    rwa [show (17*k+r)%17=r%17 by omega] at p
  rw [←Ruler.add,show 17*k+17*(d-k)=17*d by omega]
  exact h.2

theorem Delay.read (h : Delay x j d) :
    (∀t, t<9 → Strip (frame x t) j 2 (idlePair t)) ∧
    frame x 9 j=decide (0<d) := by
  by_cases z : d=0
  · subst d
    exact Turn.contact (b:=false) h
  have v := h.1 9 (by omega) 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at v
  rw [decide_eq_true (by omega : 0<d)]
  exact ⟨fun _ ht => h.1 _ (by omega),v⟩

theorem Delay.hold (h : Delay x j d) (q : Cold x j 0 (path w)) (l : t≤17*d) :
    Cold (frame x t) j t (path w) := by
  induction t with
  | zero => rw [Ruler.origin];exact q
  | succ t ih => exact (ih (by omega)).next (h.1 _ l)

theorem Delay.hot (h : Delay x j d) (q : Cold x j 0 (path w)) :
    Hot (frame x (17*d)) j (path w) :=
  ⟨(h.hold q (Nat.le_refl _)).phase_eq (by omega),h.2⟩

theorem Delay.before (h : Delay x j d) (q : Cold x j 0 (path w))
    (l : t<714*w.length+17*(w.count true+d)) :
    Strip (frame x t) (j-↑(width (path w))) 2 (idlePair t) := by
  have g := complete (path w)
  rw [duration] at g
  by_cases u : t<17*d
  · have z := Buffer.farPair (h.hold q (by omega : t≤17*d)) (h.1 _ u)
    unfold idlePair clock at *
    rwa [show (t+offset (path w))%17=t%17 by omega] at z
  have z := Buffer.warmPair (h.hot q) (t:=t-17*d) (by rw [duration];omega)
  rw [←Ruler.add,Nat.add_sub_of_le (by omega : 17*d≤t)] at z
  unfold idlePair clock at *
  rwa [show (t-17*d+offset (path w))%17=t%17 by omega] at z

theorem Delay.add (h : Delay x j d) (q : Cold x j 0 (path w)) :
    Delay (frame x (714*w.length)) (j-↑(width (path w))) (w.count true+d) := by
  constructor
  · intro t ht
    rw [←Ruler.add]
    have z := h.before q (t:=714*w.length+t) (by omega)
    unfold idlePair clock at *
    rwa [show (714*w.length+t)%17=t%17 by omega] at z
  have p : Hot (frame x (17*d)) j (path w++[]) := by
    rw [List.append_nil]
    exact h.hot q
  have z := p.travel.2
  rw [←Ruler.add,duration,show 17*d+(714*w.length+17*w.count true)=
    714*w.length+17*(w.count true+d) by omega,Ruler.add] at z
  exact z

def sample (n k : Nat) := 714*n+17*k+9

/-- Until the common comparison date the same two-bit input is
presented to every future instruction, for all counts at least k. -/
theorem Delay.compare (h : Delay x j d) (q : Cold x j 0 (path w))
    (l : k≤w.count true+d) :
    let a := j-↑(width (path w))
    (∀t, t<sample w.length k → Strip (frame x t) a 2 (idlePair t)) ∧
    frame x (sample w.length k) a=decide (k<w.count true+d) := by
  have u := ((h.add q).shift l).read
  constructor
  · intro t ht
    unfold sample at ht
    by_cases low : t<714*w.length+17*k
    · exact h.before q (by omega)
    have v := u.1 (t-(714*w.length+17*k)) (by omega)
    rw [←Ruler.add,←Ruler.add,show 714*w.length+(17*k+(t-(714*w.length+17*k)))=t by omega] at v
    unfold idlePair clock at *
    rwa [show (t-(714*w.length+17*k))%17=t%17 by omega] at v
  rw [sample,Nat.add_assoc,Ruler.add,Ruler.add]
  exact u.2.trans (by simp;omega)

end Rule30.Grid.Revisit.Threshold
