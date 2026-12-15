import Rule30.WatchHeadCanalOffsetClock

/-! Same stationary pulse before the mark on every flag choice.
A time-only decoder recovers the entire choice after a first loss. -/
namespace Rule30.SparseTag.Square.Offset
open Rotor.Front.Pair.Compass.Queue.Flare
open Cable.Oscillator (pin)
open Cable.Oscillator renaming count → OscCount
open Column.Heartbeat (lost pulse breaks)
open Pivot (domain tempo K missTime)
set_option maxRecDepth 4500

variable (n : Nat) (xs w : Bits)

def release := tempo n-elapsed n xs
variable (a : xs.length=armSize n)
include a

theorem early : elapsed n xs≤tempo n := by
  have := prior n xs a
  unfold tempo Cable.Duplex.T K;omega

theorem arrives : run (physical n xs w) (release n xs)=run (Pivot.physical n w) (tempo n) := by
  rw [physical,←run_add,release,Nat.add_sub_of_le (early n xs a)]

theorem ready : Key.Open (run (physical n xs w) (release n xs)) (OscCount (tempo n)) true := by
  rw [arrives n xs w a]
  exact Pivot.synced n w

theorem west (i : Int) (l : i<142+72*↑(tempo n)+32*↑(elapsed n xs)) :
    physical n xs w i=Rotor.Front.Pair.Compass.Queue.Flare.bit (47+(i-site 0)) := by
  have g := Back.past (Key.base (ready n xs w a))
  have h := early n xs a
  obtain ⟨k,e⟩ := periodic n xs
  rw [g i (by unfold Key.address OscCount release Rotor.Front.Pair.Compass.Queue.Flare.gate;omega)]
  apply Rotor.Front.Pair.Compass.Queue.Flare.same
  unfold release Key.address OscCount Rotor.Front.Pair.Compass.Queue.Flare.gate site
  omega

theorem armed : Armed (physical n xs w) (site 0) :=
  Cable.Oscillator.primed fun i l => west n xs w a i (by unfold site at l;omega)

theorem firstAlarm : first (physical n xs (intact n)) (stamp n xs+1) := by
  have g := ready n xs (intact n) a
  have h : run (physical n xs (intact n)) (release n xs) (pin (tempo n))=true := by
    rw [arrives n xs _ a];exact Pivot.released n
  have u := Key.sent (Key.starting (armed n xs _ a).1) g h
  have l := early n xs a
  rwa [show stamp n xs+1=release n xs+3+26*(OscCount (tempo n)+2) by
    unfold stamp release OscCount missTime Cable.Oscillator.delay;omega]

omit a in
private theorem breakAt {x : Row} {t : Nat} (b : Armed x (site 0)) (e : first x (t+1)) :
    (∀i<t,run x i 2=pulse i) ∧ pulse t=true ∧ run x t 2=false ∧ breaks x t := by
  obtain ⟨_,f,c,d⟩ := Column.Heartbeat.clock b e
  simp only [Column.Heartbeat.pattern,Nat.mul_zero,Nat.add_zero] at f c
  exact ⟨f,c,d,Column.Heartbeat.missing b e⟩

theorem positive :
    let x := physical n xs (intact n)
    (∀t<stamp n xs,run x t 2=pulse t) ∧ pulse (stamp n xs)=true ∧
    run x (stamp n xs) 2=false ∧ breaks x (stamp n xs) := by
  exact breakAt (armed n xs (intact n) a) (firstAlarm n xs a)

variable (p : domain n w)
include p

theorem ringsAt : Rotor.Front.Pair.Compass.Queue.Flare.rings (physical n xs w) ↔ w=intact n := by
  rw [Key.exact (Key.starting (armed n xs w a).1) (ready n xs w a),arrives n xs w a]
  exact Pivot.decides n p

theorem spatial : Prefix.alarm.eventually (physical n xs w) ↔ w=intact n := by
  rw [Prefix.hears,ringsAt n xs w a p]

theorem loss : (∃i,lost (physical n xs w) i) ↔ w=intact n := by
  rw [Column.Heartbeat.event (armed n xs w a),ringsAt n xs w a p]

theorem exactBreak (t : Nat) : breaks (physical n xs w) t ↔ t=stamp n xs ∧ w=intact n := by
  rw [Column.Heartbeat.first_miss (armed n xs w a)]
  constructor
  · intro g
    have e := (ringsAt n xs w a p).mp g.rings
    subst w
    exact ⟨Nat.succ.inj (g.unique (firstAlarm n xs a)),rfl⟩
  rintro ⟨rfl,rfl⟩
  exact firstAlarm n xs a

theorem recoverBreak (t : Nat) (h : breaks (physical n xs w) t) : decode n t=xs := by
  rw [((exactBreak n xs w a p t).mp h).1,readDate n xs a]

theorem forever (e : w≠intact n) :
    let x := physical n xs w
    Column.Heartbeat.intact x ∧ (∀t,run x t 2=pulse t) ∧
    ∀r,0<r → (∀t,run x (t+r) 2=run x t 2) → 11≤r := by
  have q := Column.Heartbeat.rhythm (armed n xs w a) (fun g => e ((ringsAt n xs w a p).mp g))
  simpa only [Nat.mul_zero,Nat.add_zero] using q

theorem trace : Tide.Beat.Trace Prefix.alarm (put n xs w) (clock n xs w) := by
  refine ⟨loaded ..,initialRank n xs w a p,rfl,steady n xs w a p,?_,?_⟩
  · intro t l
    rw [actual,physical,←run_add]
    rw [(recover n xs w a p).1] at l
    apply Pivot.quiet n p
    have := prior n xs a
    unfold missTime Cable.Oscillator.delay tempo Cable.Duplex.T K Square.count;omega
  rw [actual,spatial n xs w a p,source n xs w a p]

end Rule30.SparseTag.Square.Offset
