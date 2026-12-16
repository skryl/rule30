import Rule30.DoubleRelayBobbinTrackSoloFencePatch

/-! Every tick in the interval is classified, including the joins from the pilot to the wire and on to the next pilot. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false

namespace Stage
variable {s : Job} (p : Stage s)

def Window (x : Row) := Keep p.pilot x (p.depth+1) ∧ Wire.Installed p.depth p.hops x

def next : Stage s where
  x := Wire.patch p.depth p.hops p.pilot
  beginAt := p.receipt+2
  header i h := (Wire.keep p.pilot _ _ (Nat.lt_trans (by decide) p.room.1)
    i (by omega)).symm.trans (p.upper i h)

theorem ready : p.Window p.next.x :=
  ⟨Wire.keep _ _ _ (Nat.lt_trans (by decide) p.room.1),
    Wire.installed _ _ _ (Nat.lt_trans (by decide) p.room.1)⟩

theorem release : p.receipt=p.depth+2*p.hops := by
  have := p.room
  unfold receipt
  omega

theorem progress : p.beginAt+20≤p.receipt ∧ p.receipt+2=p.next.beginAt := by
  have := p.margin
  rw [p.release]
  exact ⟨by omega,by rw [←p.release];rfl⟩

theorem hold : Keep p.x p.next.x p.beginAt :=
  p.keeps.join (p.ready.1.small (by have := p.margin;omega))

variable {p} {x y : Row}

theorem Window.transport (h : p.Window x) (a : Keep x y (p.receipt+2)) : p.Window y := by
  rw [p.release] at a
  exact ⟨h.1.join (a.small (by omega)),h.2.transport a (by have := p.room;omega)⟩

theorem Window.priority (h : p.Window x) :
    ∀j≥p.ray,p.pilot j=x j := by
  intro j l
  have m := p.margin
  exact h.1 j (by omega)

theorem Window.plays (h : p.Window x) (t : Nat) (a : p.beginAt≤t) (b : t≤p.depth) :
    run x t 11=flash (t-p.beginAt) := by
  rw [←h.1.sample (by omega),←p.plays,Nat.add_sub_of_le a]

theorem Window.start (h : p.Window x) : run x p.beginAt 11=true := by
  rw [h.plays _ (by omega) (by have := p.margin;omega),Nat.sub_self]
  decide

theorem Window.launched (h : p.Window x) :
    run x p.tick (11+↑p.hops)=heads s.source s.payload p.rank := by
  rw [←p.head]
  have a := p.room
  have b := p.margin
  exact light_cone (fun _ l _ => (h.priority _ (by omega)).symm)

theorem Window.loaded (h : p.Window x) : Wire.Loaded (run x p.tick) p.hops := by
  rw [←p.room.2]
  exact h.2.load (by have := p.room;omega)

theorem Window.output (h : p.Window x) :
    run x p.receipt 11=(!heads s.source s.payload p.rank) := by
  rw [receipt,run_add,h.loaded.actual,h.launched]

theorem Window.toggle (h : p.Window x) (b : Bool) :
    alarm (Wire.set (run x p.tick) (11+↑p.hops) b) (p.hops-1) ↔ b=true :=
  h.loaded.detect (by have := p.room;omega) b

theorem Window.positive (h : p.Window x) {t : Nat} (d : t+1=p.receipt) :
    alarm x t ↔ heads s.source s.payload p.rank=true := by
  have k := p.room.1
  have e : t=p.tick+(p.hops-1) := by unfold receipt at d;omega
  have v := h.loaded.heard (by omega)
  rw [h.launched] at v
  rw [e,alarm]
  rw [alarm] at v
  simpa only [←run_add,←Nat.add_assoc] using v

theorem Window.before (h : p.Window x) {t : Nat} (l : p.beginAt≤t)
    (b : t+1<p.receipt) : ¬alarm x t := by
  rintro ⟨f,g,j⟩
  by_cases a : t<p.depth
  · rw [h.plays _ l (by omega),flash] at f
    rw [h.plays _ (by omega) (by omega),flash] at g
    simp at f g
    omega
  have m := p.room.1
  rw [p.release] at b
  by_cases d : (t+1)%2=p.depth%2
  · rw [h.2.quiet (by omega) b d] at g;contradiction
  by_cases w : t=p.depth
  · rw [h.2.quiet (by omega) (by omega) (by omega)] at j;contradiction
  rw [h.2.quiet (by omega) (by omega) (by omega)] at f;contradiction

theorem Window.classified (h : p.Window x) {t : Nat} (l : p.beginAt≤t)
    (b : t<p.receipt+2) (guard : run x (p.receipt+2) 11=true) :
    alarm x t ↔ t+1=p.receipt ∧ heads s.source s.payload p.rank=true := by
  rcases Nat.lt_trichotomy (t+1) p.receipt with a|a|a
  · exact iff_of_false (h.before l a) (by omega)
  · rw [h.positive a,and_iff_right a]
  apply iff_of_false _ (by omega)
  rintro ⟨_,g,j⟩
  rcases (show t+1=p.receipt+2 ∨ t+2=p.receipt+2 by omega) with f|f
  · rw [f,guard] at g;contradiction
  rw [f,guard] at j;contradiction

end Stage

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
