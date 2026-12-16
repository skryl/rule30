import Rule30.CompassBellApertureSevenSoundPortRivetRepriseStrip

/-! All-time receiver checks, also for a diagnostic intervention.
Up to the comparison row the lower field fixes the entire
stationary receiver. The ordinary alarm requires four sites. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reprise.Compact

structure History (y : Nat → Row) : Prop where
  front : ∀i≤916,Lower (y i) 0 (8+i)
  later : ∀i,y (916+i)=run (y 916) i

structure Heard (y : Nat → Row) (d : Nat) : Prop where
  before : ∀i<d,Reef.Rhythm (y i) i
  first : Meter.Thirteen.FirstAt (fun i=>Sound.alarmBit.fires (y i)) d
  low : y d 0=false
  marker : Reef.gate (y d)=true

def Steady (y : Nat → Row) := ∀i,Reef.Rhythm (y i) i

variable (n : Nat)

theorem history : History (run (seed n)) := by
  refine ⟨?_,fun _=>run_add ..⟩
  intro i h
  have s := landed n
  rw [show 916=i+(916-i) by omega,run_add] at s
  have a := Fork.westward (Latch.west s) (i+13*(n+1))
  rw [show wall n-41*↑(916-i:Nat)-41*↑(i+13*(n+1):Nat)=0 by
    unfold wall Pin.base Pin.hops Pin.epoch;omega] at a
  exact a.phase (by omega)

theorem cutHistory (t i : Nat) (h : t≤916) : History (call n t i) := by
  constructor
  · intro u a j
    rw [cone _ _ _ _ a _ (by unfold wall Pin.base Pin.hops Pin.epoch;omega)]
    exact (history n).front u a j
  intro u
  rw [call,Pin.change,if_neg (by omega),Pin.change,if_neg (by omega),
    show 916+u-t=916-t+u by omega,run_add]

variable {n : Nat} {z k d : Nat} {y : Nat → Row}

theorem History.until (a : History y) (m : Nat) (g : ∀i<m,¬hit (run (y 916) i) 0) :
    Lower (run (y 916) m) 0 (8+(916+m)) := by
  induction m with
  | zero => exact a.front _ (by omega)
  | succ m ih => exact (ih (fun _ l=>g _ (by omega))).next (g _ (by omega))

theorem History.clear (a : History y) (m : Nat) (g : ∀i<m,¬hit (run (y 916) i) 0)
    (u : Nat) (l : u≤916+m) : Reef.Rhythm (y u) u := by
  apply Reef.shape
  by_cases h : u≤916
  · exact a.front _ h
  have f := a.until (u-916) (fun _ r=>g _ (by omega))
  rwa [←a.later,show 916+(u-916)=u by omega] at f

theorem History.heard (a : History y) (f : Canal.First (y 916) 0 d)
    (p : Pulse (run (y 916) d) 0) : Heard y (916+d+1) := by
  have r := Reef.command p.1
  have g (u : Nat) (l : u<916+d+1) := a.clear _ f.2 u (Nat.le_of_lt_succ l)
  have e : y (916+d+1)=Rule30.step (run (y 916) d) := by
    rw [Nat.add_assoc,a.later];rfl
  have h : run (y 916) d 1=true := p.now.2
  rw [h] at r
  exact ⟨g,⟨by dsimp only;rw [e];exact r.alarm.mpr rfl,fun _ l=>(g _ l).silent⟩,
    by rw [e];exact r.out,by rw [e];exact r.marker⟩

def stations (n k : Nat) := 981+13*n-k
def loss (n k d : Nat) := 916+(d+129*stations n k)+1

def Valid (z k d : Nat) (test : Nat → Nat → Bool) :=
  z%2^span k=plate%2^span k ∧ inspect test d (8+k) (z >>> span k)=true

instance (z k d : Nat) (test : Nat → Nat → Bool) : Decidable (Valid z k d test) := by
  unfold Valid
  infer_instance

theorem position (n k : Nat) (l : k≤52) : place n k-41*↑(stations n k)=0 := by
  unfold place stations wall Pin.base Pin.hops Pin.epoch
  omega

theorem History.send (a : History y) (e : Ends n (y 916) z)
    (l : k≤52) (q : Valid z k d sends) : Heard y (loss n k d) := by
  have r := e.cut l q.1
  obtain ⟨u,p⟩ := Canal.signal q.2 (place n k)
  have f := deliver u p (stations n k)
  rw [position n k l,←r] at f
  exact a.heard f.1 f.2

theorem History.hush (a : History y) (e : Ends n (y 916) z)
    (l : k≤52) (q : Valid z k d sleeps) : Steady y := by
  have r := e.cut l q.1
  have f := Canal.silent q.2 (place n k) (stations n k)
  rw [position n k l,←r] at f
  exact fun i=>a.clear i (fun j _=>f j) i (by omega)

end Reprise.Compact

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
