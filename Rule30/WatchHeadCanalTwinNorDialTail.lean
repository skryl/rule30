import Rule30.WatchHeadCanalTwinNorDialSignal

/-! Starting at command 11, the same three views repeat on the
same four sites, including both possible terminal commands. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Dial
open Meter.Thirteen
open Compass.Pulse (Word)
set_option Elab.async false

def ending (x : Row) (k : Nat) : Word :=
  match (k-8)%3 with
    | 0 => Link.read x
    | 1 => Cycle.zero x
    | _ => Cycle.one x

def finish (y : Nat → Row) (k : Nat) := ending (y (26+Cycle.time k)) k

variable {x : Row} {y : Nat → Row} {p : Two.Data} {k : Nat} {a : Bool}

theorem infinite (h : Link.Quiet y) (a : Bool) (e : 11≤k) :
    finish y k=(Split.current (a,false) k).tape := by
  let j := (k-8)/3
  obtain ⟨v,w,b⟩ := Cycle.cycle (p:=(false,false)) (by decide) j
  obtain ⟨r,s,u,_⟩ := Cycle.clock j
  obtain ⟨c,d,f⟩ := h.1 (j+2)
  simp only [show Cycle.date (j+2)=26+Cycle.date j by unfold Cycle.date;omega,
    Nat.add_assoc] at c d f
  rw [Split.continuing _ _ e,finish,ending]
  have l : k=Cycle.turn j ∨ k=Cycle.turn j+1 ∨ k=Cycle.turn j+2 := by
    unfold Cycle.turn j;omega
  rcases l with m|m|m
  · rw [m,v,r,show (Cycle.turn j-8)%3=0 by unfold Cycle.turn;omega]
    exact c
  · rw [m,w,s,show (Cycle.turn j+1-8)%3=1 by unfold Cycle.turn;omega]
    exact d
  rw [m,b,u,show (Cycle.turn j+2-8)%3=2 by unfold Cycle.turn;omega]
  exact f

theorem finite (h : Link.Report y (lap a)) (s : 11≤k) (l : k≤Split.stop a) :
    finish y k=(Split.current (a,true) k).tape := by
  cases a
  · rw [show k=11 by change k≤11 at l;omega]
    exact h.2.1.2.2.2
  change k≤14 at l
  have e : k=11 ∨ k=12 ∨ k=13 ∨ k=14 := by omega
  rcases e with rfl|rfl|rfl|rfl
  · exact h.2.1.1
  · exact h.2.1.2.1
  · exact h.2.1.2.2.1
  exact h.2.1.2.2.2

theorem Panel.tail (h : Panel x p) (s : 11≤k) (l : Split.Covers p k) :
    finish (later x) k=(Split.current p k).tape := by
  obtain ⟨a,b⟩ := p
  cases b
  · exact infinite h.off a s
  exact finite h.on s (l.resolve_right (Ne.symm Bool.false_ne_true))

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Dial
