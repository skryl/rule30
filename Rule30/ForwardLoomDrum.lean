import Rule30.ForwardLoomWeaveWeighZero

/-! On the last weighing block, follow the diagonals of two stationary
cells. The mark appears on the eastern cell at tick 1,052. Then the
western cell loses its rhythm at tick 1,084.
The high extension above the pulse is unrestricted. -/
namespace Rule30.ForwardLoom.Drum
open HiddenTile Weave Weave.Block Weave.WeighZero
open Ruler (frame)

def clip (s : Page) (k : Nat) : Bool :=
  (List.range s.count).all fun i =>
    decide (k≤s.width i ∧ s.value i%2^k=s.low%2^k)

def scan (p w d : Nat) : Nat → Bool
  | 0 => true
  | n+1 => decide (w%2^(d+1)=field weigh p%2^(d+1)) &&
      scan (p+1) (tick w) (d-1) n

def Diagonal (x : Row) (j : Int) (d a n : Nat) : Prop :=
  ∀ t, a≤t → t<a+n →
    Strip (frame x t) j (d-t+1) (field weigh (2+t))

theorem clipped {s : Page} {k : Nat} {x : Row} {j : Int}
    (ok : clip s k=true) (h : s.On x j) : Strip x j k s.low := by
  obtain ⟨i,hi,w⟩ := h
  have e := of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_range.mpr hi))
  have r := w.trim e.1 e.2
  intro t ht
  rw [r t ht,Nat.testBit_mod_two_pow]
  simp [ht]

theorem read {x : Row} {j : Int} {a n d p w k : Nat}
    (ok : scan p w d n=true) (h : Strip (frame x a) j k w)
    (l : d+n≤k) (f : n≤d) :
    ∀ t, t<n → Strip (frame x (a+t)) j (d-t+1) (field weigh (p+t)) := by
  induction n generalizing a d p w k with
  | zero => omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true,decide_eq_true_eq] at ok
    intro t ht
    cases t with
    | zero =>
      simp only [Nat.add_zero,Nat.sub_zero]
      have r := h.trim (by omega) ok.1
      intro i hi
      rw [r i hi,Nat.testBit_mod_two_pow]
      simp [hi]
    | succ t =>
      rw [show a+(t+1)=a+1+t by omega,show d-(t+1)=d-1-t by omega,
        show p+(t+1)=p+1+t by omega]
      exact ih ok.2 h.next (by omega) (by omega) t (by omega)

def test (s : Page) (d a n : Nat) :=
  clip s (d-a+n) && scan (2+a) s.low (d-a) n

theorem screen {x : Row} {j : Int} {s : Page} {d a n : Nat}
    (ok : test s d a n=true) (f : a+n≤d) (h : s.On (frame x a) j) :
    Diagonal x j d a n := by
  rw [test,Bool.and_eq_true] at ok
  intro t lo hi
  have z := read ok.2 (clipped ok.1 h) (by omega) (by omega) (t-a) (by omega)
  rw [show a+(t-a)=t by omega,show d-a-(t-a)=d-t by omega,
    show 2+a+(t-a)=2+t by omega] at z
  exact z

def shift : Nat → Nat → Nat
  | 0, w => w
  | t+1, w => tick (shift t w)

theorem travel {x : Row} {j : Int} {k w a : Nat}
    (h : Strip (frame x a) j k w) (t : Nat) :
    Strip (frame x (a+t)) j (k-2*t) (shift t w) := by
  induction t with
  | zero => simpa [shift]
  | succ t ih =>
    rw [←Nat.add_assoc,shift,show k-2*(t+1)=k-2*t-2 by omega]
    exact ih.next

set_option maxRecDepth 8192 in
theorem strike {x : Row} {j : Int} (h : state1024.On (frame x 1024) j) :
    frame x 1084 (j+11)≠(field weigh (2+1084)).testBit 11 := by
  have w := clipped (k:=132) (by decide +kernel) h
  have z := travel w 60 11 (by decide)
  have f : (shift 60 state1024.low).testBit 11≠(field weigh (2+1084)).testBit 11 := by
    decide +kernel
  exact fun he => f (z.symm.trans he)

theorem Diagonal.add {x : Row} {j : Int} {d a n m : Nat}
    (f : Diagonal x j d a n) (g : Diagonal x j d (a+n) m) : Diagonal x j d a (n+m) := by
  intro t u v
  by_cases h : t<a+n
  · exact f t u h
  exact g t (by omega) (by omega)

end Rule30.ForwardLoom.Drum
