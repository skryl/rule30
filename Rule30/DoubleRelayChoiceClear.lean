import Rule30.DoubleRelayChoiceCompile

/-!
A single scan suffices to validate every tape suffix. Each shorter
check is a time subinterval of the initial one, with exactly the
same 64 physical sites in the stationary frame.
-/
namespace Rule30.Two.Feedback.Compile
open Routing.Op Packet Plan.Packed Recurrent Recurrent.Line Wall Pad

private theorem scan_of {z n : Nat}
    (e : ∀ t≤n, agree 64 (evolve z t >>> (n-t)) 0xaaaaaaaaaaaaaaaa=false) :
    scan z n=true := by
  induction n generalizing z with
  | zero => simpa [scan,evolve] using e 0 (by omega)
  | succ n ih =>
    rw [scan,Bool.and_eq_true,Bool.not_eq_true']
    refine ⟨e 0 (by omega),ih ?_⟩
    intro t ht
    have h := e (t+1) (by omega)
    rwa [evolve,Nat.succ_sub_succ] at h

private theorem criterion {x : Row} {qs : Letters} {d : Nat} (a : LeftEq x (Pad.tape qs d))
    (l : 280*qs.length≤6*d) :
    scan (window qs d) (520*qs.length)=true ↔
      ∀ t≤520*qs.length, ¬Has (run x t) (-6*↑(width qs.length d)-64) 64 0xaaaaaaaaaaaaaaaa := by
  have f : Has x (Pad.first qs d) (64+1040*qs.length) (window qs d) := by
    intro i hi
    rw [a _ (by unfold Pad.first Pad.width;omega),window,pack_bit,decide_eq_true hi,Bool.true_and]
  have p (t : Nat) (u : t≤520*qs.length) :
      Has (run x t) (-6*↑(width qs.length d)-64) 64
        (evolve (window qs d) t >>> (520*qs.length-t)) := by
    have g := f.after (m:=64+(520*qs.length-t)) t (by omega)
    intro i hi
    rw [Nat.testBit_shiftRight,g _ (by omega)]
    congr 1;unfold Pad.first;omega
  constructor
  · intro e t u h
    have b := scan_at e t u
    have c : agree 64 (evolve (window qs d) t >>> (520*qs.length-t)) 0xaaaaaaaaaaaaaaaa=true :=
      Wall.agrees (fun i hi => (p t u i hi).trans (h i hi).symm)
    rw [b] at c;contradiction
  intro e
  apply scan_of
  intro t u
  apply Bool.eq_false_iff.mpr
  intro b
  exact e t u ((p t u).replace (by omega) b)

theorem suffix {q : Instruction} {qs : Letters} {d : Nat}
    (l : 280*(q::qs).length≤6*d)
    (e : scan (window (q::qs) d) (520*(q::qs).length)=true) :
    scan (window qs d) (520*qs.length)=true := by
  let x := Pad.tape (q::qs) d
  have v : LeftEq x ((op q).load (Line.clock 39 (Pad.tape qs d))) := fun _ _ => rfl
  have f : LeftEq (frame x 1) (Line.clock 39 (Pad.tape qs d)) := by
    intro i p
    have a := (readied (op_safe q) v).2 i p
    change run x 13 (i+13-19)=_ at a
    rw [show i+13-19=i-6 by omega] at a
    exact a
  have g : LeftEq (frame x 40) (Pad.tape qs d) := by
    rw [show 40=1+39 by decide,frame_add]
    exact clock_read f
  have b := (criterion (x:=x) (fun _ _ => rfl) l).mp e
  rw [List.length_cons] at l b
  apply (criterion g (by omega)).mpr
  intro t u h
  apply b (520+t) (by omega)
  intro i hi
  have a := h _ hi
  unfold frame at a
  rw [translate,← run_add] at a
  rw [a]
  congr 1;unfold Pad.width;omega

/-- Exact equivalence with the original recursive validator. -/
theorem single {q : Instruction} {qs : Letters} {d : Nat}
    (l : 280*(q::qs).length≤6*d) :
    Pad.check d (q::qs)=true ↔ scan (window (q::qs) d) (520*(q::qs).length)=true := by
  induction qs generalizing q with
  | nil => rw [Pad.check,Pad.check,Bool.and_true]
  | cons p ps ih =>
    rw [Pad.check,Bool.and_eq_true]
    refine ⟨And.left,fun e => ⟨e,?_⟩⟩
    have h := suffix l e
    rw [List.length_cons] at l
    exact (ih (q:=p) (by omega)).mpr h

end Rule30.Two.Feedback.Compile
