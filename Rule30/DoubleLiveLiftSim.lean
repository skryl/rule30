import Rule30.DoubleLiveLiftAdvance

/-!
The same finite encoding and stationary alarm as the ladder.
The moving stage has a different invariant. Each increment now
writes the growing word at the same physical ray addresses.
-/
namespace Rule30.Two.Lift
open Ladder (program PC early Copy Loaded install encoder beat)
open LiveCycle (view Quiet remain delay)
open Double.Live (detector)

inductive Rel : Config PC → Row → Prop
  | enter {s : Config Transfer.PC} {x : Row} (a : s.pc≠.grow) (h : Copy s x)
      (w : Loaded s x) (q : LiveCycle.mass s%2=1 → Quiet x) : Rel (early s) x
  | move {r : Nat → Int} {x : Row} {i : Nat} {p : Int}
      (h : Ready r (view x p) i) (q : Quiet x) : Rel (read r i (view x p)) x

variable {s : Config Transfer.PC} {x : Row} {r : Nat → Int} {p : Int} {n i j t : Nat}

theorem halt_signal {c : Config PC} (h : Rel c x) :
    (detector false).fires x ↔ stopped program c := by
  cases h with
  | enter a h w q => exact Ladder.halt_signal (.enter a h w q)
  | move h q => exact iff_of_false (q 0) h.running

theorem arm (h : Ladder.Field r x) (n : Nat) (b : n%2=1) :
    ∃ t, 0<t ∧ t≤stride n ∧ Idle r (beat x t) (n+1) n ∧
      read r (n+1) (beat x t)=⟨.boost,n,0⟩ := by
  obtain ⟨t,l,a,g⟩ := init h n true
  have e : Idle r (beat x t) (n+1) n := ⟨g,by omega,by omega,by omega⟩
  exact ⟨t,l,a,e,by rw [e.readback];simp [idle,Ladder.odd,b]⟩

theorem handoff (a : s.pc≠.grow) (h : Copy s x) (w : Loaded s x)
    (q : LiveCycle.mass s%2=1 → Quiet x) (g : ¬stopped program (early s)) :
    ∃ d, 0<d ∧ Rel (step program (early s)) (run x d) ∧
      ∀ t<d, ¬(detector false).fires (run x t) := by
  let v := step Transfer.program s
  let d := (Transfer.cue x).2
  obtain ⟨pos,f,u,m,k,e⟩ := h.advance a g
  obtain ⟨r,p,w⟩ := w
  have w' : Ladder.Field r (view (run (run x d) (remain v)) p) := by
    rw [←run_add,show d+remain v=remain s from k.symm];exact w
  rw [Ladder.project s a]
  by_cases z : v.pc=.grow
  · have b : LiveCycle.mass s%2=1 := (e z).1
    have y : v.y=0 := (e z).2
    have l : LiveCycle.mass s=v.x := by
      rw [←m];change LiveCycle.mass v=_;simp [LiveCycle.mass,z,y]
    rw [show remain v=0 by simp [remain,z],run] at w'
    obtain ⟨t,_,_,ready,eq⟩ := arm w' _ b
    have readout : early v=read r (LiveCycle.mass s+1) (beat (view (run x d) p) t) := by
      rw [eq,l];simp [early,Ladder.entryPC,z,y]
    change ∃ n, 0<n ∧ Rel (early v) (run x n) ∧ _
    refine ⟨d+310*t,Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _),?_,fun k _ => q b k⟩
    rw [readout,run_add,←Ladder.moving]
    rw [←Ladder.moving] at ready
    exact .move (.idle ready) (((q b).after d).after _)
  exact ⟨d,pos,.enter z f ⟨r,p,w'⟩ (fun b => (q (m ▸ b)).after _),u⟩

theorem proceed (h : Ready r (view x p) i) (q : Quiet x) (u : Route r (view x p) i j t) :
    0<310*t ∧ Rel (step program (read r i (view x p))) (run x (310*t)) ∧
      ∀ s<310*t, ¬(detector false).fires (run x s) := by
  obtain ⟨pos,f,e⟩ := h.law u
  rw [←Ladder.moving] at f e
  rw [←e]
  exact ⟨by omega,.move f (q.after _),fun s _ => q s⟩

def simulation : Realizes program (detector false) where
  Rel := Rel
  finish := by
    intro c x h g
    exact ⟨0,(halt_signal h).mpr g⟩
  advance := by
    intro c x h g
    cases h with
    | enter a h w q => exact handoff a h w q g
    | move h q =>
      obtain ⟨j,t,u⟩ := h.exists_route
      exact ⟨_,proceed h q u⟩

theorem valid (i j : Nat) : simulation.Rel ⟨.drain,i,j⟩ (install i j) := by
  let s : Config Transfer.PC := ⟨.drain,i,j⟩
  have h : LiveCycle.Front s (Ladder.baseline i j) :=
    .carry (t:=0) (Ladder.original i j) (Transfer.initial i j) (.drain i j 0 (Nat.zero_le _))
  have c : remain s=delay i j := by simp only [s,remain,delay,Transfer.last];omega
  refine Rel.enter (by intro h;contradiction : s.pc≠.grow) ⟨_,h,?_⟩ ?_ ?_
  · intro k v
    exact Ladder.retained i j 0 k (by
      unfold Ladder.endTime;unfold delay Transfer.last at c;omega)
  · obtain ⟨r,q⟩ := (Ladder.tail i j).launch (remain s)
    refine ⟨r,↑(remain s),?_⟩
    rw [Ladder.encoded,Ladder.align]
    exact q
  intro b u
  rw [Ladder.fires]
  change (i+j)%2=1 at b
  omega

theorem correct (i j : Nat) :
    Halts (step program) (stopped program) ⟨.drain,i,j⟩ ↔
    (detector false).eventually (encoder.row (Transfer.input i j)) :=
  simulation.correct (valid i j)

end Rule30.Two.Lift
