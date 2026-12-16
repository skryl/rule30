import Rule30.TrackNeedleCausal

namespace Rule30.TrackNeedle
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Weave.Counter (Program)

theorem records {u : Word} (h : u≠[]) {p : Nat → Int} (g : Stream (encode u) p)
    (N L : Nat) :
    ∃t,N≤t ∧ Record p t ∧ ∀d,0<d → d≤L → ¬Record p (t+d) := by
  rw [identifiable _ g]
  let r := N+L+epoch u
  have l : N+L+epoch u<2^r := Nat.lt_two_pow_self
  let t := 2^r-epoch u
  have e : epoch u+t=2^r := by unfold t;omega
  refine ⟨t,by omega,newRecord h e,?_⟩
  intro d a b v
  exact between (r:=r) (s:=epoch u+(t+d)) (by omega) (by omega) ((exactRecord h).mp v)

theorem sole {u : Word} {P : CTS.Program} {t s : Nat}
    (a : Fires P (encode u) t) (b : Fires P (encode u) s) : t=s :=
  ((localTest (installed u)).mp a).unique ((localTest (installed u)).mp b)

/-- One running minimum, initialized at moving position zero. -/
def minimum (p : Nat → Int) : Nat → Int
  | 0 => 0
  | t+1 => min (minimum p t) (p t)

theorem lowTest (p : Nat → Int) (t : Nat) (i : Int) :
    i<minimum p t ↔ i<0 ∧ ∀s,s<t → i<p s := by
  induction t with
  | zero => simp [minimum]
  | succ t ih =>
    rw [minimum,Int.lt_min,ih]
    constructor
    · rintro ⟨⟨x,y⟩,z⟩
      refine ⟨x,fun s e => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ e) with l|l
      · exact y _ l
      rw [l];exact z
    rintro ⟨x,g⟩
    exact ⟨⟨x,fun _ e => g _ (Nat.lt_succ_of_lt e)⟩,g _ (Nat.lt_succ_self _)⟩

theorem pulse (p : Nat → Int) (t : Nat) : Record p t ↔ p t<minimum p t :=
  (lowTest p t _).symm

variable {m : Nat} (p : Program (Fin m)) (s : Two.Config (Fin m))

theorem nonempty : Twin.Fixed.seed p s≠[] :=
  fun e => TrackBeacon.twinWord Universal.program (Universal.initial p s)
    ((Weave.empty _).mp e)

def input := encode (Twin.Fixed.seed p s)

theorem fixed :
    (∃n,Fires Twin.Fixed.program (input p s) n) ↔ Halts (Two.step p) (Two.stopped p) s :=
  (accepts (nonempty p s) _).trans (Twin.Fixed.correct p s)

theorem quiet (l : ¬Halts (Two.step p) (Two.stopped p) s) (n : Nat) :
    ¬Fires Twin.Fixed.program (input p s) n :=
  fun a => l ((fixed p s).mp ⟨n,a⟩)

theorem reports (l : Halts (Two.step p) (Two.stopped p) s) :
    ∃n,∀t,Fires Twin.Fixed.program (input p s) t ↔ t=n := by
  obtain ⟨n,v⟩ := (fixed p s).mpr l
  exact ⟨n,fun _ => ⟨fun a => sole a v,by rintro rfl;exact v⟩⟩

end Rule30.TrackNeedle
