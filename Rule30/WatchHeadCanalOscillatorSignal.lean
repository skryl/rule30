import Rule30.WatchHeadCanalOscillatorWatch

/-! A free upper half-line at any point on the cable. The difference
from the ambient bit on the exposed cell determines whether a high
will ever go missing. -/
namespace Rule30.Cable.Oscillator
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry.Canal
open Flare
open Column.Heartbeat (lost breaks)
open Carrier (ray)

def Fresh (T : Nat) (x : Row) (u : Nat) := ∀i<nose T u,x i=run (idle T) u i

variable {T u : Nat} {x : Row} {y : Nat → Row}

theorem fresh (h : joins x u) (g : 30*u≤T) (t : Nat) (e : u≤t) :
    Fresh T (run (attach T x) t) t := by
  intro i hi
  apply agreement T h g
  unfold front cut
  unfold nose port at hi
  omega

theorem exposed (x : Row) (t : Nat) (a : t≤T) :
    run (attach T x) t (nose T t)=run x t (port t) := by
  rw [carries _ _ _ _ (by unfold nose home port seam;omega)]
  rw [show nose T t-home T=port t by unfold nose;omega]

theorem transport (a : u≤T) (h : Fresh T (y 0) u)
    (f : Sluice.Front y (nose T u) (T-u)) (t : Nat) (e : t≤T-u) :
    (y t (nose T u-↑t) ^^ ray cold (u+t) 1)=(y 0 (nose T u) ^^ ray cold u 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have z (k : Int) (r : 1≤k) (q : k≤2) :
        y t (nose T u-↑t-k)=ray cold (u+t) (1-k) := by
      rw [f.west (x:=run (idle T) u) h t (by omega) _ (by omega),←run_add,
        lineAfter T _ _ (by unfold nose port home seam;omega),ray]
      rw [show nose T u-↑t-k-home T=1-k-↑(u+t:Nat) by unfold nose port;omega]
    rw [f t e _ (by omega),Rule30.step,show nose T u-↑(t+1)=nose T u-↑t-1 by omega,
      show nose T u-↑t-1-1=nose T u-↑t-2 by omega,Int.sub_add_cancel,z 2 (by omega) (by omega),
      z 1 (by omega) (by omega),←Nat.add_assoc,Carrier.advance,
      show (1:Int)-1=0 by decide,zero]
    simpa [localRule,Bool.xor_assoc,Bool.xor_left_comm] using ih (by omega)

theorem transfer (a : u≤T) (b : 4∣T) (h : Fresh T (y 0) u)
    (f : Sluice.Front y (nose T u) (T-u)) :
    Key.Open (y (T-u)) (count T) true ∧
      y (T-u) (pin T)=(y 0 (nose T u) ^^ ray cold u 1) := by
  have z : nose T u-↑(T-u:Nat)=pin T := by unfold nose home port;omega
  constructor
  · apply Key.preserved (Key.opens (line T) T (count T) true)
    intro i hi
    change i<pin T at hi
    rw [f.west (x:=run (idle T) u) h (T-u) (by omega) _ (by omega),←run_add,
      Nat.add_sub_of_le a]
    rfl
  have w := transport a h f (T-u) (by omega)
  rwa [z,Nat.add_sub_of_le a,normal b,quiet,Bool.xor_false] at w

theorem ready (a : u≤T) (h : Fresh T x u) : Armed x (Flare.site ((8*u)%11)) := by
  have b : calibrated (idle T) T := Key.opens ..
  apply primed
  intro i hi
  have l : i<143 := by unfold Flare.site at hi;omega
  have j : i+↑u<142+72*↑T := by
    by_cases z : u=0
    · subst u;unfold Flare.site at hi;omega
    omega
  rw [h i (by have := coordinate T;unfold nose home port;omega),b.frozen.below _ _ j]
  exact same (by unfold Flare.site;omega)

theorem standing (a : u≤T) (h : Fresh T x u) : Key.begins x := by
  refine ⟨47+(2-Flare.site ((8*u)%11)),?_⟩
  intro i hi
  rw [(ready a h).1 i (by unfold Flare.site;omega)]
  exact same (by omega)

theorem flight (a : u≤T) (b : 4∣T) (h : Fresh T x u) :
    rings x ↔ x (nose T u)≠ray cold u 1 := by
  have e : Fresh T (run x 0) u := by rw [run];exact h
  obtain ⟨q,v⟩ := transfer a b e (Sluice.ordinary _ _ _)
  rw [Key.exact (standing a h) q]
  change run x (T-u) (pin T)=true ↔ _
  rw [v,run]
  simp

theorem detects (a : u≤T) (b : 4∣T) (h : Fresh T x u) :
    (∃t,lost x t) ↔ x (nose T u)≠ray cold u 1 :=
  (Column.Heartbeat.event (ready a h)).trans (flight a b h)

theorem dated (a : u≤T) (b : 4∣T) (h : Fresh T x u) (t : Nat) :
    breaks x t ↔ u+t=delay T ∧ x (nose T u)≠ray cold u 1 := by
  have e : Fresh T (run x 0) u := by rw [run];exact h
  obtain ⟨q,v⟩ := transfer a b e (Sluice.ordinary _ _ _)
  have k := ready a h
  rw [Column.Heartbeat.first_miss k]
  have sent (z : x (nose T u)≠ray cold u 1) :
      first x (T-u+3+26*(count T+2)) := by
    apply Key.sent (standing a h) q
    exact (Key.exact (standing a h) q).mp ((flight a b h).mpr z)
  constructor
  · intro r
    have p := (flight a b h).mp r.rings
    have := r.unique (sent p)
    exact ⟨by unfold delay;unfold count at *;omega,p⟩
  rintro ⟨c,z⟩
  rw [show t+1=T-u+3+26*(count T+2) by unfold delay at c;unfold count;omega]
  exact sent z

end Rule30.Cable.Oscillator
