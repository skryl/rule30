import Rule30.TrackQuorumHalf

/-! The necessary lag for a sound alarm is exponential in the
input registers, even if the source halts at entry. Compare any
input against an explicit different divergent input whose first
half extends the entire common prefix. -/
namespace Rule30.TrackQuorum.Half
open DoubleRelay.Bobbin
open TrackLyric.Half (rank)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

def bound (k : Nat) := lag+126663744351633408*2^k

theorem stretch (k : Nat) : bound k≤margin Track.Fixed.P (stem (2^k)) := by
  have a := Header.fixedSize
  have b := length (2^k)
  unfold Header.span at a
  unfold margin bound lag
  omega

theorem same (p q : Two.CM.Table) (x y u v k : Nat)
    (a : k≤rank p x y) (b : k≤rank q u v) (t : Nat) (i : Int)
    (l : t-i≤bound k) : run (board p x y) t i=run (board q u v) t i := by
  obtain ⟨c,e⟩ := common p x y _ (Nat.two_pow_pos k) (Nat.pow_le_pow_right (by decide) a)
  obtain ⟨d,f⟩ := common q u v _ (Nat.two_pow_pos k) (Nat.pow_le_pow_right (by decide) b)
  rw [board,board,←e,←f]
  have := stretch k
  exact prefixRun Track.Fixed.P (stem (2^k)) c d t i (by omega)

theorem moving (p : Two.CM.Table) (x y : Nat) :
    Track.Fixed.report (board p x y) ↔ Two.CM.Terminates p ⟨0,x,y⟩ := by
  rw [board,tape,Track.Fixed.moving,Two.CM.correct,Two.CM.partialRun]

theorem twin (p : Two.CM.Table) (x y k : Nat) (a : k≤rank p x y) :
    ¬Track.Fixed.report (board Two.CM.example3 0 k) ∧
      ∀t : Nat,∀i : Int,t-i≤bound k →
        run (board p x y) t i=run (board Two.CM.example3 0 k) t i := by
  have h := TrackLyric.Half.large Two.CM.example3 0 k
  refine ⟨?_,same p Two.CM.example3 x y 0 k k a (by omega)⟩
  rw [moving,Two.CM.example3_result]
  omega

theorem required {I : Type} (site : I → Int) (time : I → Nat)
    (F : (I → Bool) → Prop) (p : Two.CM.Table) (x y k : Nat) (a : k≤rank p x y)
    (hit : F (fun i => run (board p x y) (time i) (site i)))
    (safe : ∀n,F (fun i => run (board Two.CM.example3 0 n) (time i) (site i)) →
      Track.Fixed.report (board Two.CM.example3 0 n)) :
    ∃i : I,bound k<time i-site i := by
  apply Classical.byContradiction
  intro e
  obtain ⟨m,b⟩ := twin p x y k a
  have u (i : I) := b (time i) (site i) (Int.le_of_not_gt (fun l => e ⟨i,l⟩))
  rw [funext u] at hit
  exact m (safe k hit)

theorem registers {I : Type} (site : I → Int) (time : I → Nat)
    (F : (I → Bool) → Prop) (p : Two.CM.Table) (x y : Nat)
    (hit : F (fun i => run (board p x y) (time i) (site i)))
    (safe : ∀n,F (fun i => run (board Two.CM.example3 0 n) (time i) (site i)) →
      Track.Fixed.report (board Two.CM.example3 0 n)) :
    ∃i : I,bound (2*Universal.data (Two.CM.program p)+3*x+3*y)<time i-site i :=
  required site time F p x y _ (TrackLyric.Half.large p x y) hit safe

end Rule30.TrackQuorum.Half
