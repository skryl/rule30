import Rule30.CopperGuardFirst

/-!
The shortest train challenge is the 805th win over the launch.
Comparing it to the 302nd win gives exactly the same verdict as
the two-cell trial. Neither ordinal uses a tap calibration.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Forward
open Pulse (Word)
open Plan (Target)
open CTS (Program)
open Queue (body panel)
open Queue.Echo (Trace Launch compareAt)
open Siren (Tape after)

def challenge (j : Nat) := 1609*2^j

def Higher (L : Trace) :=
  ∃ a b, Wins L 0 0 302 a ∧ Wins L 0 a 503 b ∧ compareAt L a b true

variable {q : Program} {L : Trace} {j : Nat} {u : Tape}

theorem points (h : Launch q L 0 j (render u)) :
    Wins L 0 0 302 (603*2^j) ∧ Wins L 0 (603*2^j) 503 (challenge j) := by
  have a : Near 0 0 j := ⟨Nat.le_refl _,by have := Nat.two_pow_pos j;omega⟩
  have e : Wins L 0 0 302 (603*2^j) := by
    rw [←Nat.zero_add (603*2^j)];exact wins h a 301
  have f : Wins L 0 0 (302+503) (challenge j) := by
    rw [←Nat.zero_add (challenge j)];exact wins h a 804
  obtain ⟨_,y,z⟩ := f.split
  rw [e.unique y]
  exact ⟨y,z⟩

theorem orderAt (h : Launch q L 0 j (render u)) :
    compareAt L (603*2^j) (challenge j) (decide (u.head?=some none)) := by
  rw [←Nat.zero_add (603*2^j),challenge,←Nat.zero_add (1609*2^j)]
  rcases u with _|⟨_|b,v⟩
  · have a := h.level (m:=603) (d:=2) (k:=75) (by decide)
    have f := h.level (m:=1609) (d:=1) (k:=402) (by decide)
    simpa [compareAt] using Queue.Echo.order a f
  · have a := h.level (m:=603) (d:=1) (k:=772+1024*body (render v)) (by
      simp [render,letter,flag,body,Bool.toNat];omega)
    have f := h.level (m:=1609) (d:=12) (k:=body (render v)/2) (by
      have := Queue.twice (render v)
      simp [render,letter,flag,body,Bool.toNat];omega)
    simpa [compareAt] using Queue.Echo.order a f
  cases b
  · have a := h.level (m:=603) (d:=10) (k:=1+2*body (render v)) (by
      simp [render,letter,body,Bool.toNat];omega)
    have f := h.level (m:=1609) (d:=1) (k:=1019+1024*body (render v)) (by
      simp [render,letter,body,Bool.toNat];omega)
    simpa [compareAt] using Queue.Echo.order a f
  · have a := h.level (m:=603) (d:=12) (k:=body (render v)/2) (by
      have := Queue.twice (render v)
      simp [render,letter,body,Bool.toNat];omega)
    have f := h.level (m:=1609) (d:=1) (k:=1275+1024*body (render v)) (by
      simp [render,letter,body,Bool.toNat];omega)
    simpa [compareAt] using Queue.Echo.order a f

theorem compared (h : Launch q L 0 j (render u)) :
    Higher L ↔ u.head?=some none := by
  obtain ⟨a,b⟩ := points h
  have f := orderAt h
  constructor
  · rintro ⟨_,_,c,d,g⟩
    obtain rfl := c.unique a
    obtain rfl := d.unique b
    exact of_decide_eq_true (Queue.Echo.Scan.unique f g)
  intro g
  exact ⟨_,_,a,b,by rw [decide_eq_true g] at f;exact f⟩

def stream (p : Target) (w : Word) (t : Nat) : Trace :=
  fun i => Ruler.frame (input p w) (t+(panel (target p).prog).P*i)

theorem ordinal (p : Target) (w : Word) {m t : Nat} (h : At p w (4*m) t) :
    Higher (stream p w t) ↔ Ring p w m t 0 := by
  obtain ⟨_,v,e⟩ := packets p w m
  have f : (after (start p w) (4*m)).tape=render v := by rw [e];rfl
  have g : Launch (target p).prog (stream p w t) 0 (12*m) (render v) := by
    intro i
    rw [Nat.zero_add,stream,Ruler.add,atPacket p w h,f]
    exact (panel (target p).prog).clock _ _
  rw [compared g,link p w h,emitted p w h f]

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Forward
