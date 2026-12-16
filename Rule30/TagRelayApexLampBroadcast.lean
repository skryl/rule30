import Rule30.TagRelayApexLampBeam

/-! End-to-end alarms. One optional append edit occurs on the
source board. Another edit can erase an actual arriving high on a
distant board region, leaving all source emissions in its past. -/
namespace Rule30.TagRelay.Apex.Pin.Lamp.Beam
open HiddenTile.Fir (view view_run)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Line (Sender Link pin arrival)
open Serial (Edits)
open Retry (block flag high miss)
set_option Elab.async false

def horizon (last : Nat) := delay last+Live.showAt last
def received (r : Nat → Row) (last : Nat) := Line.feed (station r last) (delay last)
def drop (r : Nat → Row) (last n : Nat) :=
  Recurrent.toggle (r (arrival (delay last) n)) (site last)

variable {r : Nat → Row} {b : Bool} {last n k t : Nat} {e : Edits}

theorem packets (s : Sender r b) (l : k≤last) :
    Live.callAt (5*k+8)<delay last ∧
    block (pin (station r last) (delay last)) (k+1)=block (pin r 0) (k+1) ∧
    block (pin r 0) (k+1)=if b then flag else Retry.data false := by
  have p := stored _ _ l
  exact ⟨Nat.lt_of_le_of_lt p.1 p.2.2,(listen s last).packet s _ p.1⟩

theorem accepts (s : Sender r b) (a : Retry.Erasures e) (dense : Bool) (h : t≤horizon last) :
    test (received r last e) dense t ↔ b=true ∧ e 0=none ∧
      ∃k,t=delay last+Live.showAt k ∧ e (5*k+6)=none ∧ e (5*k+7)=none := by
  exact (listen s last).accepts s a _ _ (by unfold width;unfold horizon at h;omega)

theorem all_ticks (i : Nibble) (dense : Bool) (h : t≤horizon last) :
    Beacon.Long.test Beacon.Long.count dense (view (board i) ↑(delay last)) t ↔
      Retry.Live.Halts i ∧ ∃k,t=delay last+Live.showAt k := by
  have q : run (view (board i) ↑(delay last))=station (run (board i)) last :=
    funext fun t => view_run (board i) ↑(delay last) t
  rw [←ordinary,q,←Retry.Live.correct]
  exact (listen (normal i) _).ordinary (normal i) _ _ (by unfold width;unfold horizon at h;omega)

/-- The same phase 3 initial board in both experiments. Even
malicious replacements cannot forge an alarm on the quiet orbit. -/
theorem switches (dense : Bool) (e : Edits) (h : t≤horizon last) :
    ¬test (received (run (board 3)) last e) dense t ∧
    (test (station changed last) dense t ↔ ∃k,t=delay last+Live.showAt k) := by
  have z : Sender (run (board 3)) false := by
    have a := normal 3
    rw [show Retry.Live.result 3=false by decide +kernel] at a
    exact a
  have w : t-delay last+147852≤width last := by unfold width;unfold horizon at h;omega
  rw [(listen branch last).ordinary branch dense t w]
  exact ⟨(listen z last).reject z e _ _ w,by simp⟩

theorem shifted (r : Nat → Row) (last n : Nat) :
    view (drop r last n) ↑(delay last)=Line.drop (station r last) (delay last) n := by
  funext j
  rw [view,drop,Line.drop,Recurrent.toggle,Recurrent.toggle,site]
  simp only [Int.add_right_inj]
  rfl

theorem real_loss (s : Sender r true) (l : n≤last) :
    Live.erasedAt n<delay last ∧ r (Live.erasedAt n) 42512=true ∧
    r (arrival (delay last) n) (site last)=true ∧ drop r last n (site last)=false ∧
    ∀j,drop r last n j≠r (arrival (delay last) n) j ↔ j=site last := by
  have p := stored _ _ l
  have q := (listen s last).real s p.2.1
  refine ⟨Nat.lt_of_le_of_lt p.2.1 p.2.2,q.1,q.2.1,?_,fun j => Recurrent.toggle_one _ _ _⟩
  rw [drop,Recurrent.toggle,if_pos rfl]
  exact congrArg Bool.not q.2.1

theorem one_loss (s : Sender r true) (n : Nat) (dense : Bool) (h : t≤horizon last) :
    test (received r last (miss n)) dense t ↔
      ∃k,t=delay last+Live.showAt k ∧ k≠n := by
  exact (listen s last).one_loss s n _ _ (by unfold width;unfold horizon at h;omega)

theorem recovered (s : Sender r true) (n : Nat) (dense : Bool)
    (h : arrival (delay last) n+t≤horizon last) :
    Beacon.Long.test Beacon.Long.count dense (view (drop r last n) ↑(delay last)) t ↔
      ∃k,t=3897750+2709795*k := by
  rw [shifted]
  exact (listen s last).recovered s n _ _ (by unfold width;unfold Line.arrival horizon at h;omega)

/-- The next transmitted copies were already on their way before
the first receiver intervention. Their actual received bits on the
post-intervention orbit match the original emitted bits. -/
theorem already_sent (s : Sender r true) (a : n<k) (l : k≤last) :
    let after := fun j => run (drop r last n) (Live.callAt j-Live.erasedAt n) (site last)
    Live.callAt (5*k+8)<delay last ∧
    block (pin r 0) (k+1)=flag ∧ block after (k+1)=flag := by
  have p := (packets s l).1
  have q := s.payload k
  rw [if_pos rfl] at q
  refine ⟨p,q,?_⟩
  have v : Retry.fired true (miss n)=true := by rw [Retry.fired,Live.miss_opening];rfl
  have f := train s.prepared (miss n) k
  rw [if_pos v] at f
  have z (j : Nat) (u : 5*k+5≤j) (w : j≤5*k+8) :
      run (drop r last n) (Live.callAt j-Live.erasedAt n) (site last)=
        Retry.sent (r 662650) (miss n) j := by
    have m := (listen s last).delivered (miss n) j
      (by have c := (stored _ _ l).1;unfold Live.callAt Retry.tick at *;omega)
    rw [Line.pin,show delay last+Live.callAt j=
      arrival (delay last) n+(Live.callAt j-Live.erasedAt n) by
        unfold Line.arrival Live.callAt Live.erasedAt Retry.high Retry.tick;omega,
      (listen s last).after s (stored _ _ (Nat.le_trans (Nat.le_of_lt a) l)).2.1,
      ←shifted,view_run,view,Retry.delivered,show miss n j=none from
        if_neg (by unfold Retry.high;omega),Serial.untouched] at m
    exact m
  rw [Retry.block,z _ (by omega) (by omega),z _ (by omega) (by omega),
      z _ (by omega) (by omega),z _ (by omega) (by omega)]
  exact f

end Rule30.TagRelay.Apex.Pin.Lamp.Beam
