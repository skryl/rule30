import Rule30.WatchHeadCanalBarsClock

/-! Same stationary pulse before the mark on every flag choice.
Each positive first command has a common-site generated contact. -/
namespace Rule30.SparseTag.Square.Bars
open Rotor.Front.Pair.Compass.Queue.Flare
open Cable.Oscillator (pin)
open Cable.Oscillator renaming count → OscCount
open Column.Heartbeat (lost pulse breaks)
open Pivot (domain)
set_option maxRecDepth 4500

variable (n : Nat) (xs w : Bits)

theorem arrives : run (physical n xs w) (release n xs)=run (pre n xs w) (tempo n xs) := by
  rw [physical,←run_add,duration]

theorem ready : Key.Open (run (physical n xs w) (release n xs)) (OscCount (tempo n xs)) true := by
  rw [arrives n xs w]
  exact synced n xs w

theorem west (i : Int) (l : i<142+72*↑(tempo n xs)+32*↑(shift n xs)) :
    physical n xs w i=Rotor.Front.Pair.Compass.Queue.Flare.bit (47+(i-site 0)) := by
  have g := Back.past (Key.base (ready n xs w))
  have h := duration n xs
  obtain ⟨k,e⟩ := phase n xs
  rw [g i (by unfold Key.address OscCount release Rotor.Front.Pair.Compass.Queue.Flare.gate;omega)]
  apply Rotor.Front.Pair.Compass.Queue.Flare.same
  unfold release Key.address OscCount Rotor.Front.Pair.Compass.Queue.Flare.gate site
  omega

theorem armed : Armed (physical n xs w) (site 0) :=
  Cable.Oscillator.primed fun i l => west n xs w i (by unfold site at l;omega)

theorem firstAlarm : first (physical n xs (intact n)) (stamp n xs+1) := by
  have g := ready n xs (intact n)
  have h : run (physical n xs (intact n)) (release n xs) (pin (tempo n xs))=true := by
    rw [arrives n xs _];rw [output n xs _ (.inl (.inl rfl))];exact (trigger n xs _ (.inl (.inl rfl))).mpr rfl
  have u := Key.sent (Key.starting (armed n xs _).1) g h
  have l := duration n xs
  rwa [show stamp n xs+1=release n xs+3+26*(OscCount (tempo n xs)+2) by
    unfold stamp release OscCount Cable.Oscillator.delay;omega]

private theorem breakAt {x : Row} {t : Nat} (b : Armed x (site 0)) (e : first x (t+1)) :
    (∀i<t,run x i 2=pulse i) ∧ pulse t=true ∧ run x t 2=false ∧ breaks x t := by
  obtain ⟨_,f,c,d⟩ := Column.Heartbeat.clock b e
  simp only [Column.Heartbeat.pattern,Nat.mul_zero,Nat.add_zero] at f c
  exact ⟨f,c,d,Column.Heartbeat.missing b e⟩

theorem positive :
    let x := physical n xs (intact n)
    (∀t<stamp n xs,run x t 2=pulse t) ∧ pulse (stamp n xs)=true ∧
    run x (stamp n xs) 2=false ∧ breaks x (stamp n xs) := by
  exact breakAt (armed n xs (intact n)) (firstAlarm n xs)

variable (p : domain n w)
include p

theorem ringsAt : Rotor.Front.Pair.Compass.Queue.Flare.rings (physical n xs w) ↔ w=intact n := by
  rw [Key.exact (Key.starting (armed n xs w).1) (ready n xs w),arrives n xs w]
  rw [←pin,output n xs w p]
  exact trigger n xs w p

theorem spatial : Prefix.alarm.eventually (physical n xs w) ↔ w=intact n := by
  rw [Prefix.hears,ringsAt n xs w p]

theorem loss : (∃i,lost (physical n xs w) i) ↔ w=intact n := by
  rw [Column.Heartbeat.event (armed n xs w),ringsAt n xs w p]

theorem exactBreak (t : Nat) : breaks (physical n xs w) t ↔ t=stamp n xs ∧ w=intact n := by
  rw [Column.Heartbeat.first_miss (armed n xs w)]
  constructor
  · intro g
    have e := (ringsAt n xs w p).mp g.rings
    subst w
    exact ⟨Nat.succ.inj (g.unique (firstAlarm n xs)),rfl⟩
  rintro ⟨rfl,rfl⟩
  exact firstAlarm n xs

theorem forever (e : w≠intact n) :
    let x := physical n xs w
    Column.Heartbeat.intact x ∧ (∀t,run x t 2=pulse t) ∧
    ∀r,0<r → (∀t,run x (t+r) 2=run x t 2) → 11≤r := by
  have q := Column.Heartbeat.rhythm (armed n xs w) (fun g => e ((ringsAt n xs w p).mp g))
  simpa only [Nat.mul_zero,Nat.add_zero] using q

theorem trace : Tide.Beat.Trace Prefix.alarm (input xs w) (clock n xs w) := by
  refine ⟨loaded ..,initialRank n xs w p,rfl,steady n xs p,?_,?_⟩
  · intro t l
    rw [actual]
    rw [sizeInput n xs w p] at l
    by_cases e : w=intact n
    · rw [e,Prefix.fires]
      have q := quiet n xs
      have u := duration n xs
      have a := lossTime n xs
      unfold Cable.Oscillator.delay at a
      exact (firstAlarm n xs).2 _ (by omega)
    exact fun g => e ((spatial n xs w p).mp ⟨_,g⟩)
  rw [actual,spatial n xs w p,source n xs p]

end Rule30.SparseTag.Square.Bars
