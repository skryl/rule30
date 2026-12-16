import Rule30.CompassBellApertureSevenSoundPortRivetRailChain

/-! The output endpoint of the list is the single-cell Pin.
Neither the eastern row nor its register influences the lower
preparation. The oscillator watches every tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Rail

def origin (L n : Nat) := Pin.site (8*L) n+6*↑L
def finish (L n : Nat) := Pin.panel (Pin.base (8*L) n)
def install (n : Nat) (ps : Program) (x : Row) :=
  board ps (origin ps.length n) (finish ps.length n) x
def location (L n k : Nat) := origin L n-6*↑k
def answer (n : Nat) (ps : Program) (x : Row) := evaluate ps (x (origin ps.length n))

variable {m : Int} {n : Nat} {x y : Row} {ps qs : Program} {p : Op}

theorem endpoint (ps : Program) (n : Nat) :
    station (origin ps.length n) ps=Pin.site (ticks ps) n := by
  unfold station origin ticks;omega

theorem loaded (n : Nat) (ps : Program) (x : Row) :
    Pin.Prepared (install n ps x) (ticks ps) n ∧
    run (install n ps x) (ticks ps) (Pin.site (ticks ps) n)=answer n ps x := by
  have e := arrive ps (origin ps.length n) (finish ps.length n) x
  rw [endpoint] at e
  exact e

theorem result (n : Nat) (ps : Program) (x : Row) :
    Pin.Verdict (run (install n ps x)) (ticks ps) n (answer n ps x) := by
  obtain ⟨a,b⟩ := loaded n ps x
  rw [←b];exact a.follows.result

theorem start (n : Nat) (ps : Program) (x : Row) (i : Int)
    (l : origin ps.length n≤i) : install n ps x i=x i := by
  rw [install,board,join,if_neg (by omega)]

theorem prior (n : Nat) (ps : Program) (x y : Row) :
    Below (install n ps x) (install n ps y) (origin ps.length n) := by
  intro i l
  rw [install,install,board,board,join,join,if_pos l,if_pos l]

theorem test (n : Nat) (ps qs : Program) (p : Op) (x : Row) :
    let L:=(ps++p::qs).length
    let z:=run (install n (ps++p::qs) x) (ticks ps)
    let b:=location L n ps.length
    let r:=evaluate ps (x (origin L n))
    read z b=p ∧ z b=r ∧ run z 1 (b-1)=act p r ∧ run z 8 (b-6)=act p r := by
  obtain ⟨a,b⟩ := readout ps qs p (origin (ps++p::qs).length n)
    (finish (ps++p::qs).length n) x
  have u := a.raw
  have v := a.value
  rw [b] at u v
  exact ⟨a.controls,b,u,v⟩

theorem solve (n : Nat) (ps : Program) (x : Row) :
    let y:=install n ps x
    Pin.Verdict (run y) (ticks ps) n (answer n ps x) ∧
    (Sound.alarmBit.eventually y ↔ answer n ps x=true) ∧
    ((∃i,Meter.Thirteen.alarm (run y) i) ↔ answer n ps x=true) :=
  ⟨result n ps x,(result n ps x).exact⟩

end Rail

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
