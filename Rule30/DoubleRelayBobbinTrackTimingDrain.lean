import Rule30.DoubleRelayBobbinTrackTiming

/-! Exact first exhaustion on zero padding and on concatenated selections.
For n zero bits in phase p, a sweep halves 2n-p and consumes twenty
commands per unit of its decrease. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Timing
open HiddenTile.Ivy.Fifo (Word)
open Weave (Machine State)
set_option Elab.async false

def tape (P : Word) (s : State) (t : Nat) :=
  (iterateSource CTS.next (Weave.start (machine P).compile s) t).tape

theorem sticky {q : CTS.Program} {c : CTS.Config q} (h : c.tape=[]) (t : Nat) :
    (iterateSource CTS.next c t).tape=[] := by
  induction t with
  | zero => exact h
  | succ t ih => rw [iterateSource,show CTS.next c=c by rw [CTS.next,h]]; exact ih

theorem before_generation {q : CTS.Program} (c : CTS.Config q) {t : Nat}
    (h : t<c.tape.length) : (iterateSource CTS.next c t).tape≠[] := by
  induction t generalizing c with
  | zero => exact List.length_pos_iff.mp h
  | succ t ih =>
    apply ih (CTS.next c)
    rw [CTS.next]
    cases e : c.tape with
    | nil => rw [e,List.length_nil] at h;omega
    | cons b w =>
      rw [e,List.length_cons] at h
      cases b <;> simp <;> omega

theorem before_sweep (P : Word) (s : State) {t : Nat}
    (l : t<Weave.cost (machine P).compile s) : tape P s t≠[] := by
  unfold tape
  by_cases a : t<8*s.2.length
  · exact before_generation _ (by change t<(Weave.input s.2).length; rwa [Weave.length])
  rw [show t=8*s.2.length+(t-8*s.2.length) by omega, Code.plus, Weave.middleAt]
  apply before_generation
  unfold Weave.cost at l
  change t-8*s.2.length<(Weave.middle _).length
  omega

theorem before_clock (P : Word) (s : State) (k : Nat) {t : Nat}
    (l : t<Weave.clock (machine P).compile s k) : tape P s t≠[] := by
  induction k generalizing s t with
  | zero => rw [Weave.clock] at l; omega
  | succ k ih =>
    rw [clock_succ] at l
    let d := Weave.cost (machine P).compile s
    by_cases a : t<d
    · exact before_sweep _ _ a
    rw [tape,show t=Weave.cost (machine P).compile s+(t-d) from
      (Nat.add_sub_of_le (Nat.le_of_not_gt a)).symm,
      Code.plus,Weave.step,Machine.exactly]
    exact ih _ (by unfold d at *;omega)

theorem before_select (P w : Word) (h : Nat) (hP : 0<P.length)
    (l : w.length%2^(h+2)=2^h) {t : Nat} (a : t<commands P w h) :
    tape P (false,w) t≠[] := by
  have e : w.length=2^h*(4*(w.length/2^(h+2))+1) := by
    rw [Nat.mul_succ,←Nat.mul_assoc,←(quarters h).1,←l,Nat.div_add_mod]
  rw [←exact_clock _ _ _ _ hP e] at a
  exact before_clock _ _ _ a

def mass (p : Bool) (n : Nat) := 2*n-p.toNat

theorem zero_cost (P : Word) (p : Bool) (n : Nat) (hP : 0<P.length) :
    Weave.cost (machine P).compile (p,List.replicate n false)=20*n := by
  rw [sweep_cost _ _ _ hP]
  simp [ones,List.filter_replicate]

theorem division (P : Word) (p : Bool) (n : Nat) :
    ∃q k, (machine P).turn (p,List.replicate n false)=(q,List.replicate k false) ∧
       mass q k=mass p n/2 ∧ mass q k+n=mass p n := by
  cases p
  · rw [halve,List.length_replicate,thin_zeros]
    refine ⟨_,_,rfl,?_⟩
    by_cases e : n%2=1 <;> simp [mass,e] <;> omega
  rw [substitute,List.length_replicate,List.tail_replicate,thin_zeros,emit_zeros]
  refine ⟨_,_,rfl,?_⟩
  by_cases e : n%2=0 <;> simp [mass,e] <;> omega

theorem zero_first (P : Word) (hP : 0<P.length) (p : Bool) (n t : Nat) :
    tape P (p,List.replicate n false) t=[] ↔ 20*mass p n≤t := by
  generalize d : mass p n=r
  induction r using Nat.strongRecOn generalizing n p t with
  | ind r ih =>
    by_cases h : n=0
    · subst n
      exact iff_of_true (sticky (c:=Weave.start (machine P).compile (p,[])) rfl t)
        (by simp [mass] at d; omega)
    obtain ⟨q,k,a,b,c⟩ := division P p n
    rw [d] at c b
    by_cases l : t<20*n
    · exact iff_of_false (before_sweep _ _ (by rwa [zero_cost _ _ _ hP])) (by omega)
    have u := zero_cost P p n hP
    rw [tape,show t=Weave.cost (machine P).compile (p,List.replicate n false)+(t-20*n) by omega,
      Code.plus,Weave.step,Machine.exactly,a,←tape,ih _ (show mass q k<r by omega) _ _ _ rfl]
    omega

theorem phase_zero (P : Word) (hP : 0<P.length) (n t : Nat) :
    tape P (false,List.replicate n false) t=[] ↔ 40*n≤t := by
  rw [zero_first _ hP]
  simp [mass];omega

end Rule30.DoubleRelay.Bobbin.Track.Timing
