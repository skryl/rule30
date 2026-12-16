import Rule30.DoubleRelayBobbinTrackSoloFencePairTune

/-! Initialize the last pilot sample high and keep alternate highs through the westgoing flight. No pair of lows is possible before the final step. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false

namespace Pair
variable {s : Job} (p : Stage s)

def supply := Wire.patch p.depth (steps p) (tune p).pilot

def Ready (x : Row) := Keep (supply p) x (arrival p+1)

theorem ready : Ready p (supply p) := fun _ _=>rfl

theorem patch : Wire.Installed p.depth (steps p) (supply p) :=
  Wire.installed _ _ _ (by have := room p;omega)

theorem priorTo : Keep (tune p).pilot (supply p) (p.depth+1) :=
  Wire.keep _ _ _ (by have := room p;omega)

def next : Stage s where
  x := supply p
  beginAt := arrival p+1
  header i h := ((priorTo p) i (by omega)).symm.trans ((tune p).upper i h)

theorem progress : p.beginAt+20≤arrival p ∧ arrival p+1=(next p).beginAt := by
  have := p.margin
  exact ⟨by rw [release];omega,rfl⟩

theorem hold : Keep p.x (next p).x p.beginAt := by
  have k : Keep p.pilot (tune p).pilot p.depth := (tune p).keeps
  have := p.margin
  exact p.keeps.join ((k.join ((priorTo p).small (by omega))).small (by omega))

theorem loaded : Wire.Loaded (run (supply p) (fire p)) (steps p) := by
  rw [←(room p).2]
  exact (patch p).load (by have := room p;omega)

variable {p} {x y : Row}

theorem Ready.transport (h : Ready p x) (g : Keep x y (arrival p+1)) : Ready p y :=
  Keep.join h g

theorem Ready.preserves (h : Ready p x) : Keep (tune p).pilot x (p.depth+1) := by
  have := release p
  exact (priorTo p).join (Keep.small h (by omega))

theorem Ready.priority (h : Ready p x) : ∀j≥p.ray,(tune p).pilot j=x j := by
  intro j a
  have := p.margin
  exact h.preserves j (by omega)

theorem Ready.plays (h : Ready p x) (t : Nat) (l : p.beginAt≤t) (b : t<p.depth) :
    run x t 11=flash (t-p.beginAt) := by
  have g : Keep p.pilot (tune p).pilot p.depth := (tune p).keeps
  rw [←h.preserves.sample (by omega),←g.sample b,←p.plays,Nat.add_sub_of_le l]

theorem Ready.start (h : Ready p x) : run x p.beginAt 11=true := by
  rw [h.plays _ (by omega) (by have := p.margin;omega),Nat.sub_self]
  decide

theorem Ready.pivot (h : Ready p x) : run x p.depth 11=true :=
  (h.preserves.sample (Nat.lt_succ_self _)).symm.trans (cut p)

theorem Ready.launched (h : Ready p x) :
    run x (fire p) (11+↑(steps p))=heads s.source s.payload p.rank := by
  rw [←head p]
  have a := room p
  have b := p.margin
  exact light_cone (fun _ l _ => (h.priority _ (by omega)).symm)

theorem Ready.alternate (h : Ready p x) {t : Nat} (l : p.depth≤t) (q : t<arrival p)
    (e : t%2=p.depth%2) : run x t 11=true := by
  rcases Nat.eq_or_lt_of_le l with g|g
  · rw [←g,h.pivot]
  have a : Keep (supply p) x (arrival p+1) := h
  rw [←a.sample (by omega)]
  rw [release] at q
  exact (patch p).quiet g q e

theorem Ready.quiet (h : Ready p x) {t : Nat} (l : p.beginAt≤t)
    (q : t+1<arrival p) : ¬alarm x t := by
  rintro ⟨a,b⟩
  by_cases g : t+1<p.depth
  · rw [h.plays _ (by omega) (by omega),flash] at a
    rw [h.plays _ (by omega) g,flash] at b
    simp at a b
    omega
  by_cases w : t+1=p.depth
  · rw [w,h.pivot] at b;contradiction
  by_cases e : t%2=p.depth%2
  · rw [h.alternate (by omega) (by omega) e] at a;contradiction
  rw [h.alternate (by omega) q (by omega)] at b;contradiction

end Pair

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
