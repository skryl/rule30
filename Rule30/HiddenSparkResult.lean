import Rule30.HiddenSparkCode

/-!
The transfers in the finite part of the tape take place strictly
before the first report. With a long enough input all patterns
of a finite set of new digits are also reached before the report.
Neither claim makes the verdict depend on the payload.
-/
namespace Rule30.HiddenSpark
open HiddenTile HiddenTile.Relay

theorem passes (w : List Bool) (n : Nat) (l : n<w.length) :
    let x := encoder.row (true::true::w)
    let y := site n+10*↑w.length
    date n+34<917+68*w.length ∧
    run x (date n+24) (y+6)=w[n] ∧
      run x (date n+34) (y+3)=w[n] ∧
      ∀ c, run (put (run x (date n+24)) (y+6) c) 10 (y+3)=(w[n] && c) := by
  have v := reads (stream w) n
  rw [show stream w n=w[n] by simp [stream,l]] at v
  intro x y
  have g (t : Nat) (i : Int) :
      run x t (y+i)=run (seed (stream w) true true) t (site n+i) := by
    rw [show x=input w.length (stream w) true true from encoded ..,input,moved,
      show y+i-10*↑w.length=site n+i by unfold y;omega]
  refine ⟨by unfold date;omega,by rw [g];exact v.1,by rw [g];exact v.2.1,?_⟩
  intro c
  have q : put (run x (date n+24)) (y+6) c =
      move w.length (put (run (seed (stream w) true true) (date n+24)) (site n+6) c) := by
    funext i
    rw [put,move,put,show x=input w.length (stream w) true true from encoded ..,input,moved]
    split <;> rename_i hh
    · rw [if_pos (by unfold y at *;omega)]
    rw [if_neg (by unfold y at *;omega)]
  rw [q,moved,show y+3-10*↑w.length=site n+3 by unfold y;omega]
  exact v.2.2 c

theorem earlyWords (w : List Bool) (n : Nat) (l : 2^n≤w.length) (v : Nat → Bool) :
    ∃ k : Nat, 68*k<917+68*w.length ∧ ∀ i<n,
      run (encoder.row (true::true::w)) (68*k)
        (address (stream w) i+10*↑w.length+↑(68*k:Nat))=v i := by
  obtain ⟨k,u,h⟩ := every (stream w) n v
  refine ⟨k,by omega,fun i g => ?_⟩
  have q := h 0 i g
  rw [Nat.mul_zero,Nat.add_zero] at q
  rw [encoded,input,moved,
    show address (stream w) i+10*↑w.length+↑(68*k:Nat)-10*↑w.length=
      address (stream w) i+↑(68*k:Nat) by omega]
  exact q

end Rule30.HiddenSpark
