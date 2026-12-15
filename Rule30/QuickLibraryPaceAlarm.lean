import Rule30.QuickLibraryPaceSeed
import Rule30.QuickLibraryPaceRun

/-!
The actual score sets the arrival time of the pulse. One high
decision saves sixty ticks in the scan and another 180 ticks on the
finish line. The same ten sites are observed at every tick.
-/
namespace Rule30.Quick.Seven.Library.Braid.Pace
open Packet

def distance (n c h : Nat) := 76*n+9+5*c-5*h

def hitTime (a : Bool) (s : List Record) (c : Nat) :=
  runTime a s+36*distance s.length c (score a s)

variable {a : Bool} {s : List Record} {c r k n : Nat}

theorem on_line (a : Bool) (s : List Record) (c : Nat) :
    let b := bottom s.length c
    let u := runTime a s
    Wave (run (seed a s c) u) (start c+↑u) (lanes s.length) ∧
    Guard (seed a s c) b 0 u ∧
    ∀ t<u, b+↑t≤0 → ¬marker.fires (run (seed a s c) t) := by
  have arrived := (program a s c).arrive
  simp only [top,body_width,Int.add_sub_cancel] at arrived
  have bed := line a s c
  have active := (bed.after arrived.2).phase (q:=11) (by
    have := run_time a s
    omega)
  have low := bed.guard arrived.2
  rw [track_width,show start c-↑(48*lanes s.length:Nat)=bottom s.length c by
    unfold bottom;omega] at low
  refine ⟨⟨arrived.1,active⟩,low,?_⟩
  intro t ht le
  exact still (bed.after (guard_prefix arrived.2 (Nat.le_of_lt ht)))
    (by unfold bottom at le;omega) (by unfold start;omega)

theorem approach (a : Bool) (s : List Record) (c : Nat)
    (length : lanes s.length=n+k) (align : distance s.length c (score a s)=r+k)
    (space : 0<n ∨ 4≤r) :
    let u := runTime a s+36*k
    Wave (run (seed a s c) u) (12*↑r) n ∧
    Guard (seed a s c) (bottom s.length c) 0 u ∧
    ∀ t<u, bottom s.length c+↑t≤0 → ¬marker.fires (run (seed a s c) t) := by
  obtain ⟨wave,guard,quiet⟩ := on_line a s c
  have timing := run_time a s
  have bound := score_bound a s
  rw [length] at wave
  have aligned : start c+↑(runTime a s)=12*↑(r+k:Nat) := by
    unfold distance at align
    unfold start
    omega
  obtain ⟨stop,last,late⟩ := wave.travel aligned space
  have eq : start c+↑(runTime a s)-48*↑(n+k:Nat)=bottom s.length c+↑(runTime a s) := by
    unfold bottom
    omega
  rw [eq] at last late
  simp only [run_add]
  refine ⟨stop,guard.concat (last.phase (by omega)),?_⟩
  intro t ht lo
  by_cases l : t<runTime a s
  · exact quiet t l lo
  have q := late (t-runTime a s) (by omega) (by omega)
  rwa [←run_add,show runTime a s+(t-runTime a s)=t by omega] at q

theorem hit_time (a : Bool) (s : List Record) (c : Nat) :
    hitTime a s c+240*score a s=3648*s.length+419+180*c := by
  have timing := run_time a s
  have bound := score_bound a s
  unfold hitTime distance
  omega

theorem first_hit (h : c≤score a s) :
    marker.fires (run (seed a s c) (hitTime a s c)) ∧
    ∀ t<hitTime a s c, ¬marker.fires (run (seed a s c) t) := by
  let k := distance s.length c (score a s)
  have b := score_bound a s
  have le : k<lanes s.length := by unfold k distance lanes;omega
  obtain ⟨wave,_,quiet⟩ := approach a s c (r:=0) (n:=lanes s.length-k) (k:=k)
    (by omega) (by unfold k;omega) (by omega)
  constructor
  · apply (fires _).mpr
    simpa only [Int.natCast_zero,Int.mul_zero] using wave.tag
  intro t ht
  apply quiet t ht
  have := hit_time a s c
  unfold bottom start lanes
  omega

theorem locked (h : score a s<c) (bound : c≤s.length) :
    Pulse.Left (run (seed a s c) (capTime s.length c)) 1 Carrier.alt ∧
    ∀ t<capTime s.length c, ¬marker.fires (run (seed a s c) t) := by
  let k := lanes s.length
  let r := distance s.length c (score a s)-k
  have extra : k+4≤distance s.length c (score a s) := by unfold k distance lanes;omega
  obtain ⟨_,guard,quiet⟩ := approach a s c (r:=r) (n:=0) (k:=k)
    (by unfold k;omega) (by unfold r;omega) (by unfold r;omega)
  have site := finish_site bound
  have endTime : capTime s.length c≤runTime a s+36*k := by
    have := run_time a s
    unfold bottom start lanes at site
    unfold k lanes
    omega
  have arrived := west_clock (guard_prefix guard endTime) (Nat.le_refl _)
  rw [site,Nat.sub_self,wind] at arrived
  exact ⟨arrived,fun t ht => quiet t (by omega) (by omega)⟩

theorem silent (h : score a s<c) (bound : c≤s.length) (t : Nat) :
    ¬marker.fires (run (seed a s c) t) := by
  obtain ⟨stop,early⟩ := locked h bound
  by_cases e : t<capTime s.length c
  · exact early t e
  have on := held stop (t-capTime s.length c) 0 (by decide)
  rw [←run_add,show capTime s.length c+(t-capTime s.length c)=t by omega] at on
  intro signal
  have off : run (seed a s c) t 0=false := ((fires _).mp signal 0 (by decide)).symm
  exact Bool.noConfusion (off.symm.trans on)

theorem threshold (a : Bool) (s : List Record) {c : Nat} (bound : c≤s.length) :
    (∃ t, marker.fires (run (seed a s c) t)) ↔ c≤score a s := by
  constructor
  · rintro ⟨t,h⟩
    by_cases low : score a s<c
    · exact (silent low bound t h).elim
    omega
  exact fun h => ⟨_,(first_hit h).1⟩

end Rule30.Quick.Seven.Library.Braid.Pace
