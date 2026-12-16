import Rule30.CopperGuardConeAge
import Rule30.DoubleRelayBobbinTrackDichotomy
/-!
Two terminating tests. The first allows any effective local event
on a finite history. The second requires no bound on signal latency
but starts from an actual Binary launch near source exhaustion.
-/
namespace Rule30.Copper.GuardCone
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age elapsed)
open Queue.Flare.Focus.Path (state live)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false


def horizon (c : Clock) (a : Int) (d : Nat) (i : Int) :=
  (2*budget c a d i).log2

def sees (f : Nat → Bool) (n : Nat) := (List.range (n+1)).any f

def Sent (c : Clock) (i : Int) (lag : Nat) (f : Nat → Bool) :=
  ∃r n t u : Nat, Ready c r n ∧ spot c r n+↑t≤i ∧ u≤c.P*n+t+lag ∧ f u=true

def stop (p : Program) (w : Word) (n : Nat) := decide ((state p w n).tape=[])

def Near (c : Clock) (p : Program) (w : Word) (i : Int) (lead : Nat) :=
  ∃j, live p w j ∧ spot c (j+1) (elapsed p w j)≤i ∧ CTS.halted (state p w (j+lead))

variable {c : Clock} {a i : Int} {d lag lead : Nat} {p : Program} {w : Word}

theorem West.deadline (h : West c.x a d) (f : Nat → Bool)
    (g : (∃t,f t=true) → Sent c i lag f) :
    sees f (5*budget c a d i+lag)=true ↔ ∃t,f t=true := by
  simp only [sees,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨t,_,e⟩;exact ⟨t,e⟩
  intro e
  obtain ⟨r,n,t,u,z,l,b,v⟩ := g e
  have q := h.arrival z l
  exact ⟨u,by omega,v⟩

theorem West.localTest (h : West c.x a d) (f : Row → Bool)
    (g : (∃t,f (run c.x t)=true) → Sent c i lag (fun t => f (run c.x t))) :
    sees (fun t => f (run c.x t)) (5*budget c a d i+lag)=true ↔
    ∃t,f (run c.x t)=true := h.deadline _ g

theorem West.terminal (h : West c.x a d) (e : c.E=age 0 w)
    (g : Halts CTS.next CTS.halted (CTS.initial p w) → Near c p w i lead) :
    stop p w (horizon c a d i+lead)=true ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  rw [stop,decide_eq_true_eq]
  constructor
  · exact fun z => ⟨_,z⟩
  intro q
  obtain ⟨j,l,b,v⟩ := g q
  have u : j+1≤horizon c a d i := h.rank (actual e l) b
  exact DoubleRelay.Bobbin.Track.halt_later (x:=CTS.initial p w) v (by omega)

theorem encodedTest (f : Encoding) (v : Word) (r : c.x=f.row v)
    (e : c.E=age 0 w)
    (g : Halts CTS.next CTS.halted (CTS.initial p w) → Near c p w i lead) :
    stop p w (horizon c (f.start v) f.left.bits.length i+lead)=true ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  have a : West c.x (f.start v) f.left.bits.length := by rw [r];exact encoded f v
  exact a.terminal e g

end Rule30.Copper.GuardCone
