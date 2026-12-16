import Rule30.DoubleRelayBobbinTrackSoloFenceKnockWedge

/-! Keep the measured bit on site 11. One earlier high is changed to a low
at the station, then the last open guard and polarity are recalibrated. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock
open Rotor.Front.Pair.Compass
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false
set_option maxHeartbeats 2000000

open Pair (arrival steps fire tune)
variable {s : Job} (p : Stage s)

def target (u k d : Nat) := decide (d+2<u+2*k ∧ d%2=u%2)

def supply := fill (Wire.choose p.depth (steps p)) (p.depth+1)
  (target p.depth (steps p)) (tune p).pilot (2*steps p+1)

def Ready (x : Row) := Keep (supply p) x (arrival p+1)

theorem fresh : Keep (tune p).pilot (supply p) (p.depth+1) :=
  (filled (Wire.port p.depth (steps p) (by have := Pair.spacious p;omega)) (p.depth+1)
    (target p.depth (steps p)) (tune p).pilot (2*steps p+1)).1

def advance : Stage s where
  x := supply p
  beginAt := arrival p+1
  header i h := ((fresh p) i (by omega)).symm.trans ((tune p).upper i h)

theorem hold : Keep p.x (advance p).x p.beginAt := by
  have := p.margin
  have k : Keep p.pilot (tune p).pilot p.depth := (tune p).keeps
  exact p.keeps.join ((k.join ((fresh p).small (by omega))).small (by omega))

variable {p} {x : Row}

theorem Ready.keeps (h : Ready p x) : Keep (tune p).pilot x (p.depth+1) := by
  have := Pair.release p
  exact (fresh p).join (Keep.small h (by omega))

theorem Ready.priority (h : Ready p x) : ∀i≥p.ray,(tune p).pilot i=x i := by
  have := p.margin
  exact fun i l => h.keeps i (by omega)

theorem Ready.atDepth (h : Ready p x) {d : Nat} (a : p.depth<d) (b : d≤arrival p) :
    Wire.choose p.depth (steps p) x d=target p.depth (steps p) d := by
  have r := Wire.port p.depth (steps p) (by have := Pair.spacious p;omega)
  rw [←r.same (Keep.small h (show d+1≤arrival p+1 by omega))]
  exact (filled r (p.depth+1) (target p.depth (steps p)) (tune p).pilot
    (2*steps p+1)).2 d a (by rw [Pair.release] at b;omega)

theorem Ready.pilot (h : Ready p x) (t : Nat) (l : p.beginAt≤t) (b : t<p.depth) :
    run x t 11=flash (t-p.beginAt) := by
  have a := (Pair.ready p).plays t l b
  have e := ((Pair.ready p).preserves.rev.join h.keeps).sample (show t<p.depth+1 by omega)
  exact e.symm.trans a

theorem Ready.start (h : Ready p x) : run x p.beginAt 11=true := by
  rw [h.pilot _ (by omega) (by have := p.margin;omega),Nat.sub_self]
  decide

theorem Ready.high (h : Ready p x) {d : Nat} (l : p.depth≤d) (b : d+2<arrival p)
    (q : d%2=p.depth%2) : run x d 11=true := by
  rcases Nat.eq_or_lt_of_le l with e|a
  · rw [←e,←h.keeps.sample (by omega),Pair.cut]
  have f := h.atDepth a (by omega)
  rw [Pair.release] at b
  rwa [Wire.choose,if_pos (by omega),if_pos q,view_eq,target,decide_eq_true ⟨b,q⟩] at f

theorem Ready.low (h : Ready p x) {d : Nat} (l : d+2=arrival p) : run x d 11=false := by
  have u := Pair.spacious p
  have v := Pair.release p
  have f := h.atDepth (d:=d) (by omega) (by omega)
  rwa [Wire.choose,if_pos (by omega),if_pos (by omega),view_eq,target,
    decide_eq_false (by omega)] at f

theorem Ready.quiet (h : Ready p x) {d : Nat} (a : p.beginAt≤d) (l : d+3<arrival p) :
    ¬Pair.alarm x d := by
  rintro ⟨e,f⟩
  by_cases t : d+1<p.depth
  · rw [h.pilot _ a (by omega),flash] at e
    rw [h.pilot _ (by omega) t,flash] at f
    simp at e f
    omega
  by_cases q : d%2=p.depth%2
  · rw [h.high (by omega) (by omega) q] at e;contradiction
  rw [h.high (by omega) (by omega) (by omega)] at f;contradiction

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock
