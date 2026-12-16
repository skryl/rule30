import Rule30.TrackPostRun

namespace Rule30.TrackPost
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State input origin
open TrackCable (Message Wire)
open TrackNative (Impact Corridor hit delay rank)
open TrackStripe (input origin edge depth growing scan EndAt Known learned raw)
open TrackSeed (boundAge levelAt)
open TrackNext (site ray decode)

variable {u : Word} (h : u≠[]) {j a : Nat}

include h in
theorem bitGate (w : 0<a) (p : 2^(j+1)∣a) :
    (trace u a (lag j) == trace u 0 (lag j))=true ↔ 2^(j+2)∣a := by
  have l := (TrackNative.eligible w).mp p
  rw [beq_iff_eq,TrackNative.eligible w]
  rcases Nat.lt_or_eq_of_le l with y|y
  · have e := (originIff (j:=j) h w).mpr ((TrackNative.eligible w).mpr (by omega))
    exact iff_of_true (e.2 _ (Nat.le_refl _)) (by omega)
  exact iff_of_false (label h w y.symm).2.1 (by omega)

def passBit (u : Word) (a j : Nat) :=
  trace u a (lag j) == trace u 0 (lag j)

include h in
theorem fork (j : Nat) (b : Bool) (v : Word) :
    let A := launch j (b::v)
    let F := 2^j
    passBit u (A+F) j=b ∧ passBit u (A+3*F) j= !b := by
  dsimp only
  have high : passBit u (launch (j+3) v) j=true := by
    have w := (Queue.range (j+3) v).1
    have f := Queue.aligned (j+3) v
    exact (bitGate h w (Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) f)).mpr
      (Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) f)
  have low (t : Nat) (w : 0<t) (e : level t=j+1) : passBit u t j=false := by
    exact Bool.eq_false_iff.mpr (fun x => (label h w e).2.1 (beq_iff_eq.mp x))
  have := Nat.two_pow_pos j
  cases b
  · rw [long]
    exact ⟨low _ (by omega) (rank (fall ..)),high⟩
  rw [TrackNeedle.short]
  exact ⟨high,low _ (by omega) (rank (rise ..))⟩

/-- At an arbitrary later post, changing the sample at the
current one flips the bit at the same lag. Every earlier sample
there is unaffected because the change cannot arrive sooner. -/
theorem influence (u : Word) (a j n : Nat) {y : Row}
    (x : Rightmost y (run (input u) (a+lag j)) (col u a)) :
    run y n (col u (a+n))= !trace u (a+n) (lag j) ∧
    ∀m,m<n → run y m (col u (a+n))=run (input u) (a+lag j+m) (col u (a+n)) := by
  have f : col u (a+n)=col u a+↑n := by unfold col;omega
  constructor
  · rw [trace,show a+n+lag j=a+lag j+n by omega,run_add,f]
    exact Bool.eq_not_of_ne (x.after n).1
  intro m l
  rw [run_add]
  exact (x.after m).2 _ (by omega)

end Rule30.TrackPost
