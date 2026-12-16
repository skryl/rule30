import Rule30.DoubleRelayBobbinTrackSoloFenceKnockBarrier
import Rule30.DoubleRelayBobbinTrackSoloFenceCallRow

/-! Even the two receivers without a separate announcement must break the pilot. The last open guard and the ninth tick of the next pilot give incompatible phases. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock
set_option Elab.async false
set_option maxHeartbeats 2000000

namespace Lock

variable {x : Row} {s : Job} {w v : Stage s} {m p : Nat}

theorem guard {t k : Nat} (z : 0<k) (h : Wire.Open (run x t) (11+↑k) k) :
    run x (t+k-1) 11=false := by
  have g := h (k-1) (by omega)
  rwa [←run_add,show (11:Int)+↑k-↑(k-1:Nat)-1=11 by omega,
    show t+(k-1)=t+k-1 by omega] at g

theorem Starts.reset (a : Starts w x) (l : m+p≤w.beginAt+119)
    (z : 0<p) (t : Nat) (h : w.beginAt≤t) (b : run x t 11=false)
    (c : Starts v x) (j : t+2≤v.beginAt) (k : v.beginAt≤t+3) :
    ¬Repeats x m (v.beginAt+10) p := by
  intro e
  have r := v.margin
  have q := c (v.beginAt+9) (by omega) (by omega)
  rw [Nat.add_sub_cancel_left,show flash 9=false from rfl] at q
  rw [a.pin l z e t h (by omega),flash] at b
  rw [a.pin l z e _ (by omega) (by omega),flash] at q
  simp at b q
  omega

theorem fence (s : Job) (n : Nat) (l : m+p≤(s.stage n).beginAt+119) (z : 0<p) :
    ∃d,m≤d ∧ d<(s.stage (n+1)).beginAt+10 ∧ s.row (11-↑d)≠s.row (11-↑(d+p:Nat)) := by
  have a (i : Nat) : Starts (s.stage i) s.row :=
    fun t l r => (s.window i).plays _ l (by omega)
  have q := s.reach n
  have b : run s.row (s.receipt n-1) 11=false :=
    guard (by have := (s.stage n).room;omega) (s.window n).loaded.1
  exact broken ((a n).reset l z _ (by omega) b (a (n+1)) (by omega) (by omega))

theorem dual (s : Job) (n : Nat) (l : m+p≤(Pair.stage s n).beginAt+119) (z : 0<p) :
    ∃d,m≤d ∧ d<(Pair.stage s (n+1)).beginAt+10 ∧
      Pair.row s (11-↑d)≠Pair.row s (11-↑(d+p:Nat)) := by
  have a (i : Nat) : Starts (Pair.stage s i) (Pair.row s) := (Pair.window s i).plays
  have q := Pair.reach s n
  have b : run (Pair.row s) (Pair.receipt s n-1) 11=false :=
    guard (by have := Pair.room (Pair.stage s n);omega) (Pair.window s n).wired
  exact broken ((a n).reset l z _ (by omega) b (a (n+1)) (by omega) (by omega))

theorem call (s : Job) (n : Nat) (l : m+p≤(Call.stage s n).beginAt+119) (z : 0<p) :
    ∃d,m≤d ∧ d<Call.base (Call.stage s n)+4 ∧
      Call.row s (11-↑d)≠Call.row s (11-↑(d+p:Nat)) := by
  let w := Call.stage s n
  have v := Call.room w
  have k : Call.Fits w (Call.row s) := Call.window s n
  have a : Starts w (Call.row s) := fun t l r =>
    (k.1.sample (by omega)).symm.trans (w.ready.plays t l (by omega))
  have q := k.announced
  have d := w.margin
  exact broken (a.pair l z (Call.base w+2) (by omega) q.1 q.2.1)

end Lock

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock
