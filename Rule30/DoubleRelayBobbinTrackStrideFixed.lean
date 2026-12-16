import Rule30.DoubleRelayBobbinTrackStrideExact

/-! The first possible warning and the interval between tests are computable from the binary input length and one fixed constant. No queue evaluation is used. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Stride
open HiddenTile.Ivy.Fifo (Word)
open Weave (State)
open Timing (ones mass)
set_option Elab.async false
variable {P w : Word} {s : State} {j k n : Nat}

theorem point (a : Approaches P w) (h : 0<P.length) (i : Nat) :
    Triple (boundary P w) (date P w i) ↔ Ends (boundary P w) (date P w i+30) :=
  signal a h (by unfold date;omega)

theorem increasing (h : 1<P.length) (u : j<k) : date P w j<date P w k := by
  have t := Nat.mul_lt_mul_of_pos_left u (show 0<P.length-1 by omega)
  unfold date candidate
  omega

theorem one (h : 1<P.length) (u : Triple (boundary P w) (date P w j))
    (v : Triple (boundary P w) (date P w k)) : j=k := by
  have e := unique (by omega) u v (by unfold date;omega) (by unfold date;omega)
  rcases Nat.lt_trichotomy j k with b|b|b
  · have := increasing (w:=w) h b;omega
  · exact b
  have := increasing (w:=w) h b;omega

theorem minPayload : 2251799880794112≤Fixed.P.length := by
  have size : (Weave.Counter.Small.symbols Universal.size).B=2097152 := by
    rw [Universal.size_eq]
    change 2^((3*(312*719)+2).log2+1+1)=2097152
    have l : Nat.log2 672986=19 := by
      have a : 19≤Nat.log2 672986 := (Nat.le_log2 (by decide)).mpr (by decide)
      have b : Nat.log2 672986<20 := (Nat.log2_lt (by decide)).mpr (by decide)
      omega
    rw [show 3*(312*719)+2=672986 by decide,l]
  rw [Fixed.P,Binary.payload,Alphabet.program_length,Alphabet.size,size]
  have h := (Weave.Counter.Small.symbols Universal.size).capacity_min
    (Weave.Counter.Small.machine Universal.program)
  rw [size] at h
  omega

theorem minStride : 18014399046352888≤8*(Fixed.P.length-1) := by
  have := minPayload;omega

variable (p : Fin n → Two.Instr (Fin n)) (u : Two.Config (Fin n))

def slot (i : Nat) := date Fixed.P (Fixed.raw p u) i

theorem initial : slot p u 0 + 30 = 5*(Fixed.input p u).length := by
  have l : 0<(Fixed.raw p u).length := by
    apply List.length_pos_iff.mpr
    exact Alphabet.nonempty _ _ (Alphabet.represents _ _ (Weave.Counter.Small.present _))
  change _=5*(Weave.input (Fixed.raw p u)).length
  rw [slot,date,candidate,Weave.length,Nat.mul_zero]
  omega

theorem gap (i : Nat) : slot p u (i+1) = slot p u i + 8*(Fixed.P.length-1) :=
  progression _ _ _

theorem fixed : (∃i,Triple (CTS.initial Fixed.source (Fixed.input p u)) (slot p u i)) ↔
    Halts (Two.step p) (Two.stopped p) u :=
  (sampled (Fixed.approaches p u) (List.length_pos_iff.mpr Fixed.nonempty)).trans
    (Fixed.correct p u)

theorem terminal (i : Nat) : Triple (CTS.initial Fixed.source (Fixed.input p u)) (slot p u i) ↔
    Ends (CTS.initial Fixed.source (Fixed.input p u)) (slot p u i+30) :=
  point (Fixed.approaches p u) (List.length_pos_iff.mpr Fixed.nonempty) i

end Rule30.DoubleRelay.Bobbin.Track.Stride
