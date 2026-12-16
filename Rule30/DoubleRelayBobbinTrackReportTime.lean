import Rule30.DoubleRelayBobbinTrackFixedVolume

/-! Exact elapsed time in the moving Queue observer. Every nonterminal
command at address j advances the launch rank and moves the address to
j+3. The final clearances cost three times the empty launch rank. -/
namespace Rule30.DoubleRelay.Bobbin.Track.ReportTime
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false
variable (p : CTS.Program)

theorem finish (j : Nat) :
    Queue.skip j false+Queue.launch j []=4*2^j ∧ 3*2^j≤Queue.skip j false := by
  rw [Queue.vacant,Queue.skip,if_neg (by decide),Nat.pow_succ]
  omega

theorem geometry {x : Row} {m t : Nat}
    (r : Queue.Report p.size (Queue.data p).length x m t)
    {j : Nat} {w : Word} (e : x=Queue.install p j w) :
    t+(Queue.panel p).P*Queue.launch j w=(Queue.panel p).P*(4*2^(j+3*m)) ∧
      (Queue.panel p).P*(3*2^(j+3*m))≤t := by
  induction r generalizing j w with
  | @finish x d g =>
    subst x
    cases w with
    | nil =>
      obtain ⟨_,rfl⟩ := (Queue.last ..).mp g
      rw [Queue.ticks,(Queue.hardware ..).1,Nat.mul_zero,Nat.add_zero,←Nat.mul_add,
        (finish j).1]
      exact ⟨rfl,Nat.mul_le_mul_left _ (finish j).2⟩
    | cons b w =>
      have h := ((Queue.step ..).mp g).1
      contradiction
  | @advance x d m u g r ih =>
    subst x
    cases w with
    | nil =>
      have h := ((Queue.last ..).mp g).1
      contradiction
    | cons b w =>
      obtain ⟨_,rfl⟩ := (Queue.step ..).mp g
      have h : Ruler.frame (Queue.install p j (b::w)) (Queue.ticks (Queue.data p).length
          (Queue.install p j (b::w)) (Queue.cost p j b w)) =
          Queue.install p (j+3) (w++Queue.production p j b) := by
        rw [Queue.ticks,(Queue.hardware ..).1]
        exact Queue.result p j b w
      obtain ⟨z,f⟩ := ih h
      rw [show j+3*(m+1)=j+3+3*m by omega,Queue.ticks,(Queue.hardware ..).1]
      refine ⟨?_,Nat.le_trans f (Nat.le_add_left _ _)⟩
      rw [←z,←(Queue.crossed p j b w).2,Nat.mul_add]
      omega

theorem encoded {w : Word} {m t : Nat}
    (r : Queue.Report p.size (Queue.data p).length ((Queue.code p).row w) m t) :
    t+(Queue.panel p).P*Queue.launch 0 w=(Queue.panel p).P*(4*2^(3*m)) ∧
      (Queue.panel p).P*(3*2^(3*m))≤t := by
  simpa only [Nat.zero_add] using geometry p r (Queue.encoded p w)

theorem lower {w : Word} {m t : Nat}
    (r : Queue.Report p.size (Queue.data p).length ((Queue.code p).row w) m t) :
    2^(3*m)≤t := by
  have h := (Queue.fixedClock (Queue.ready p w)).2
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0<3))
    (Nat.le_trans (Nat.le_mul_of_pos_left _ h) (encoded p r).2)

end Rule30.DoubleRelay.Bobbin.Track.ReportTime

namespace Rule30.DoubleRelay.Bobbin.Track.Fixed
open Rotor.Front.Pair.Compass
set_option Elab.async false
variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem report_delay (j : Nat) (h : Binary.Live p s j) {k t : Nat}
    (r : Queue.Report 8 (Queue.data source).length (encoding.row (input p s)) k t) :
    2^(52*j+54)≤k ∧ 2^(3*2^(52*j+54))≤t := by
  have d := delay_min p s j h (Queue.sound (Queue.ready source (input p s)) r).1
  exact ⟨d,Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 3 d))
    (ReportTime.lower source (w:=input p s) r)⟩

end Rule30.DoubleRelay.Bobbin.Track.Fixed
