import Rule30.TwoRayInput

/-!
Packed evaluator for the first phase of a stored two-counter record.
Use the exact finite cone ending at the marker for every queried site.
Stop a ray search at its first difference. This avoids evaluation of
the full recursive spacetime diagram even in the binary encoder.
-/
namespace Rule30.Two.Ray.Fast
open Arithmetic Ruler
open Transit.Post (marker ray delta)

def cell (t d : Nat) := (Packet.evolve (2^d) t).testBit 0

theorem cell_eq (t d : Nat) : cell t d=bank t (14-d) := by
  have h : Packet.Has marker (14-d) (1+2*t) (2^d) := by
    intro j _
    rw [Nat.testBit_two_pow,marker]
    exact decide_eq_decide.mpr (by omega)
  simpa only [Int.natCast_zero,Int.add_zero] using
    h.after (m:=1) t (Nat.le_refl _) 0 (Nat.zero_lt_succ _)

def scan (v : Tape) (a : Nat) : Nat → Nat
  | 0 => a
  | n+1 => if v a then a else scan v (a+1) n

theorem scan_eq (v : Tape) (n : Nat) : scan v 0 n=Odometer.first v n := by
  let k := Odometer.first v n
  obtain ⟨le,before,last⟩ := Odometer.first_spec v n
  have go : ∀ (b a : Nat), a+b=n → a≤k → scan v a b=k := by
    intro b
    induction b with
    | zero => intro a e h;rw [scan];unfold k at *;omega
    | succ b ih =>
      intro a e h
      rw [scan]
      by_cases l : a<k
      · rw [before a l]
        exact ih _ (by omega) (by omega)
      have m : a=k := by omega
      have r : v a=true := by
        cases u : v a with
        | true => rfl
        | false =>
          rw [m] at u
          have g := last u
          unfold k at *
          omega
      rw [if_pos r,m]
  exact go n 0 (Nat.zero_add _) (Nat.zero_le _)

def distance (i : Nat) :=
  scan (fun d => cell (2^i) d ^^ decide (d=0)) 0 (2*2^i)

theorem coordinate (i : Nat) : 14-(distance i : Int)=ray i := by
  have h : (fun d => cell (2^i) d ^^ decide (d=0))=delta i := by
    funext d
    rw [cell_eq,delta,marker]
    congr 1
    exact decide_eq_decide.mpr (by omega)
  rw [distance,h,scan_eq,ray]

def find (t : Nat) (w : Tape) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let k := find t w n
    if cell (t+k) (distance n) = w n then k else k+2^n

theorem find_eq (t : Nat) (w : Tape) (n : Nat) : find t w n=sync t w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [find,ih,cell_eq,coordinate]
    simp only [sync,Transit.Front.find,Transit.Front.sample,Nat.pow_zero,
      Nat.one_mul,Nat.zero_add,bank]

def phase (w : List Bool) := find 0 (fun i => w[i]?.getD false) w.length

theorem packed : Stored.phase=phase := by
  funext w
  exact (find_eq _ _ _).symm

def encoder : Encoding :=
  { Stored.encoder with
    start := fun w => Stored.start (phase w)
    data := fun w => Stored.patch (phase w) }

theorem encoder_eq : encoder=Stored.encoder := by
  rw [encoder,← packed]
  rfl

end Rule30.Two.Ray.Fast
