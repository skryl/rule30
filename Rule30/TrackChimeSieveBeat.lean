import Rule30.TrackChimeSieveResult

/-! An exact delay from the stream of local activations. The
countdown counts only arrivals, never ordinary Rule 30 ticks.
It uses at most 529 for a source operation. -/
namespace Rule30.TrackChime.Sieve
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxHeartbeats 300000

def Beat (f : Nat → Bool) (n m : Nat) :=
  n<m ∧ f m=true ∧ ∀r,n<r → r<m → f r≠true

inductive Count (f : Nat → Bool) (n : Nat) : Nat → Nat → Prop where
  | zero : Count f n 0 n
  | succ {d k m : Nat} : Count f n d k → Beat f k m → Count f n (d+1) m

theorem Beat.unique {f : Nat → Bool} {n m k : Nat} (a : Beat f n m) (b : Beat f n k) :
    m=k := by
  rcases a with ⟨l,h,p⟩
  rcases b with ⟨r,g,q⟩
  by_cases e : m<k
  · exact False.elim (q m l e h)
  by_cases z : k<m
  · exact False.elim (p k r z g)
  omega

theorem Count.unique {f : Nat → Bool} {n d k m : Nat} (a : Count f n d k)
    (b : Count f n d m) : k=m := by
  induction a generalizing m with
  | zero => cases b;rfl
  | succ p e ih =>
    cases b with
    | succ t l =>
      have r := ih t
      subst_vars
      exact e.unique l

theorem exactBeat {f : Nat → Bool} {q n : Nat} (h : 0<q)
    (g : ∀m,f m=true ↔ q ∣ m) (e : q ∣ n) :
    Beat f n (n+q) := by
  refine ⟨by omega,(g _).mpr (Nat.dvd_add e (Nat.dvd_refl q)),?_⟩
  intro r l b z
  have y := Nat.dvd_sub (g r |>.mp z) e
  have := Nat.le_of_dvd (show 0<r-n by omega) y
  omega

theorem exactCount {f : Nat → Bool} {q n : Nat} (h : 0<q)
    (g : ∀m,f m=true ↔ q ∣ m) (e : q ∣ n) (d m : Nat) :
    Count f n d m ↔ m=n+d*q := by
  have t : Count f n d (n+d*q) := by
    induction d with
    | zero => simp only [Nat.zero_mul,Nat.add_zero];exact .zero
    | succ d ih =>
      rw [Nat.succ_mul,←Nat.add_assoc]
      exact .succ ih (exactBeat h g (Nat.dvd_add e (Nat.dvd_mul_left q d)))
  exact ⟨fun z => z.unique t,fun v => v.symm ▸ t⟩

def count : Option Bool → Nat
  | some true => 529
  | some false => 265
  | none => 133

theorem finite (b : Option Bool) : count b≤529 := by
  cases b with
  | none => decide
  | some v => cases v <;> decide

theorem pulses (q : Nat) (b : Option Bool) :
    count b*(q*2^Ray.depth b)=18*q+(Drum.work b+1)*q+(if b=none then 2*q else 0) := by
  cases b with
  | none => simp [count,Ray.depth,Drum.work];omega
  | some v => cases v <;> simp [count,Ray.depth,Drum.work] <;> omega

variable (p : CTS.Program) (w : Word) (i : Nat)

def stream (u n : Nat) := (lamp p w n u).active

theorem frequency (n : Nat) :
    stream p w (duration p w i) n=true ↔ 2^index p w i ∣ n :=
  launches (unit p w)

theorem delay (m : Nat) :
    let n := Ray.launchAt p w Drum.once i
    let b := (line p w i).head?
    let q := Cone.half p w i
    Count (stream p w (duration p w i)) n (count b) m ↔ m=n+18*q+(Drum.work b+1)*q+(if b=none then 2*q else 0) := by
  obtain ⟨a,v,l⟩ := exponent p w Drum.once i
  have y : 2^index p w i ∣ Ray.launchAt p w Drum.once i := ⟨a,v⟩
  dsimp only
  rw [exactCount (Nat.two_pow_pos _) (frequency p w i) y,index,Nat.pow_add,←scale,pulses,
    Nat.add_assoc,Nat.add_assoc,Nat.add_assoc]

end Rule30.TrackChime.Sieve
