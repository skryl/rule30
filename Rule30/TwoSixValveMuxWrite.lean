import Rule30.TwoSixValveMuxRoute

/-!
Feed a six-ray target test into the routed line. Its output
agrees tick for tick with the original pipeline, including
arbitrarily late setup after a tap search. The six target
channels already contain every new phase needed on acceptance.
-/
namespace Rule30.Two.Six.Valve.Mux
open Ray.Field (Board Calibrated)
open Arithmetic (Tape)

def routed (x : Channels) (r start : Tape) (i : Nat) :=
  emit (reduced x r start i) r start i

variable {s : Board} {x y : Channels} {r start : Tape} {i j t b a : Nat}

theorem mapped (e : ∀ k j, j<i → x k j=y k j) :
    routed x r start i t=routed y r start i t := by
  unfold routed emit
  split
  · apply cause
    intro k j l _
    have h : pick x r start i k (side j)=pick y r start i k (side j) :=
      causal_pick (fun k j l _ => e k j l)
    rw [reduced,reduced,h]
    split
    · exact e k j l
    dsimp only
    split
    next g => rw [g,e _ _ l]
    rfl
  rfl

theorem before (l : t<i) : routed x r start i t=false := cold l

theorem output (h : Calibrated s) (g : Locked s r i a) (l : a≤b)
    (start : Tape) (k : Nat) :
    routed (physical s b) r start i (k+i)=true ↔
      start k=true ∧ 2^i ∣ b+k-a := by
  rw [routed,identical h g l,sent]
  have e := aligned h g (b+k-a)
  rw [Nat.add_sub_of_le (by omega)] at e
  rw [e]

def compare (x : Channels) (r : Tape) (i d : Nat) :=
  routed x r (fun t => Pipe.agree i d (x t)) i

theorem writer (h : Calibrated s) (g : Locked s r i a) {q : Tape}
    (f : Pipe.Locked s q i a) (l : a≤b) (p : 0<i) (d t : Nat) :
    compare (physical s b) r i d t=Pipe.hit s q i d b t := by
  by_cases z : t<i
  · exact (before z).trans (Pipe.cold z).symm
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt z)
  have u := Pipe.aligned h f (b+k-a)
  rw [Nat.add_sub_of_le (by omega)] at u
  apply Bool.eq_iff_iff.mpr
  rw [e,Nat.add_comm,compare,output h g l,Pipe.trial p,u]
  rfl

theorem found {z : Scout.Line} {u : Pipe.Port} (e : Scout.Found s (u.width+6) z)
    (h : Calibrated s) (g : Locked s r u.width a)
    (f : Pipe.Locked s u.phase u.width a) (l : a≤b) (p : 0<u.width) (d t : Nat) :
    compare (fun k => Scout.taps s z (b+k)) r u.width d t=Scout.hit s z u b d t := by
  rw [e.hit h,←writer h g f l p]
  have v : (fun k => Pipe.agree u.width d (Scout.taps s z (b+k)))=
      (fun k => Pipe.agree u.width d (physical s b k)) := funext fun _ => e.agree h _ d
  unfold compare
  rw [v]
  exact mapped (fun k j u => e.signal h _ _ (by omega))

/-- New phase bits use ordinary shift-register outputs. At the
ready time t+i+3 their ages are at most i+3. -/
def fresh (x : Channels) (r : Tape) (i n : Nat) : Tape :=
  fun j => if j<i then r j else if j<i+3 then
    Pipe.shift (fun k => x k j) 0 (i+3-slot j) n else false

theorem refresh (g : Locked s r i a) (l : b≤a) :
    Locked s (fresh (physical s b) r i (a-b+(i+3))) (i+3) a := by
  intro j t
  rw [fresh]
  by_cases y : j<i
  · rw [if_pos y];exact g j y
  have u := fits j
  rw [if_neg y,if_pos t,show a-b+(i+3)=a-b+slot j+(i+3-slot j) by omega,
    Pipe.passes,Nat.zero_add,physical,show b+(a-b+slot j)=a+slot j by omega]
  rfl

theorem retained (h : Calibrated s) (g : Locked s r i a) (l : a≤b)
    (e : compare (physical s b) r i j (t+i)=true) :
    Locked s (fresh (physical s b) r i (t+(i+3))) (i+3) (b+t) := by
  obtain ⟨_,u⟩ := (output h g l _ t).mp e
  have x := (aligned h g _).mpr u
  rw [Nat.add_sub_of_le (by omega)] at x
  have y := refresh x (show b≤b+t by omega)
  rw [Nat.add_sub_cancel_left] at y
  exact y

end Rule30.Two.Six.Valve.Mux
