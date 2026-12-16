import Rule30.DoubleRelayBobbinTrackPostClashFlight

/-! No ultimately periodic western side can reproduce the entire
history of two consecutive columns in Bell, even allowing arbitrary
changes to the eastern data. The bound applies to finite runs too. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bell.Clash
open HiddenTile.Birch (Exterior)
open HiddenTile.Ivy.Fifo (Word)
open TrackChime.Courier
open Resume (Record)
set_option Elab.async false
set_option maxHeartbeats 600000

variable {P w : Word} {H : Prop} (h : Latch.Emitter P w H)
variable {d : Int} {z : Row} {a p : Nat}

theorem long (n : Nat) : 20002≤(stamp h n).hops :=
  Nat.le_trans (size h (before h n) (rank (index P w n))) (Nat.le_add_right ..)

theorem launch (n : Nat) :
    ∃u b,Mask.Pin (Post.source (run (part h n).x (stamp h n).date) (stamp h n).hops)
      (Mask.control (stamp h n).hops) u b :=
  ⟨_,_,Mask.ready (before h n).x (stamp h n).date (stamp h n).hops
    (Resume.permit (before h n).clock P w (rank (index P w n)))⟩

theorem arrived (n : Nat) : ∃b,Sink.Launch (run (part h n).x (stamp h n).receipt) 0 b := by
  obtain ⟨u,b,g⟩ := launch h n
  rw [Record.receipt,run_add]
  exact ⟨_,Mask.receipt g (Nat.lt_of_lt_of_le (by decide) (long h n))⟩

theorem ceiling (n : Nat) : (stamp h n).landing<stop (index P w n) :=
  Nat.lt_of_le_of_lt (observed h n).early (after _ _)

/-- Every new installation changes an actual sensor value after
the old deadline and within 145760 ticks of the next launch. -/
theorem disagreement (n : Nat) :
    ∃t,stop (index P w n)<t ∧ t≤(stamp h (n+1)).date+145760 ∧
      run (part h n).x t (-884) ≠ run (row h) t (-884) := by
  obtain ⟨b,old⟩ := arrived h n
  obtain ⟨u,b',g⟩ := launch h (n+1)
  have e := ceiling h n
  have f := future h n
  rw [Record.landing] at e
  obtain ⟨t,l,a⟩ := tight old g (long h (n+1)) (by omega)
  have f₁ := long h (n+1)
  have c := ceiling h (n+1)
  rw [Record.landing,Record.receipt] at c
  have r := (histories h (n+1)).2.1 t (by omega) (-884) (by decide)
  rw [r] at a
  exact ⟨t,Nat.lt_of_not_le (fun v => a ((histories h n).2.1 t v _ (by decide))),l,a⟩

def window (n : Nat) (d : Int) := (d+884+↑(stamp h (n+1)).date+145760).toNat

/-- Through two consecutive columns alone, there is an explicit
lower bound on preperiod plus period for every finite replay. -/
theorem cost (n : Nat) (agree : Pair (row h) z d (window h n d))
    (ext : Exterior z a p) (pos : 0<p) :
    85177*bound (rank (index P w n))+85180*index P w n<a+p+d.natAbs := by
  have e := ceiling h n
  have f := future h n
  have q := (observed h n).early
  have w₀ := long h n
  have u : 32708≤bound (rank (index P w n)) := by
    unfold Record.landing Record.receipt at q;omega
  by_cases narrow : d< -884-↑(stop (index P w n))
  · unfold stop probe at narrow;omega
  have f₁ := long h (n+1)
  have c := ceiling h (n+1)
  rw [Record.landing,Record.receipt] at c
  have g : Pair (part h (n+1)).x z d (window h n d) := by
    intro t l
    have b := agree t l
    unfold window at l
    rw [transfer (fixed h (n+1)) t d (by unfold west;omega),
      transfer (fixed h (n+1)) t (d+1) (by unfold west;omega)]
    exact b
  obtain ⟨v,old⟩ := arrived h n
  obtain ⟨v',b,r⟩ := launch h (n+1)
  rw [Record.landing] at e q
  have t := fastPrice (L:=884+stop (index P w n)) old r (long h (n+1)) (by omega)
    (fun j l => (later h n).2 j (by unfold west;omega)) (by omega)
    (by unfold window;omega) g ext pos
  unfold stop probe at t;omega

theorem excludes (d : Int) (ext : Exterior z a p) (pos : 0<p) :
    ¬∀t,run (row h) t d=run z t d ∧ run (row h) t (d+1)=run z t (d+1) := by
  intro agree
  have e := cost h (a+p+d.natAbs) (d:=d) (fun t _ => agree t) ext pos
  unfold index at e;omega

theorem aperiodic (a p : Nat) (pos : 0<p) : ¬Exterior (row h) a p :=
  fun e => excludes h 15 e pos (fun _ => ⟨rfl,rfl⟩)

end Rule30.DoubleRelay.Bobbin.Track.Post.Bell.Clash
