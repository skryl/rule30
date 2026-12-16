import Rule30.CopperGuardKnock

/-!
The two cells are stationary throughout a trial. Launch selection,
the start of the challenge and its midpoint remain external.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard
open Pulse (Word)
open Plan (Target)
open Queue (panel Panel)
open Siren (Tape after)
open Ruler (frame)
open CTS (initial next)
open Copper (site)

theorem shiftRun (x : Row) (t i : Nat) (c : Int) :
    run (frame x t) i c=run (run x t) i (c+↑t) := by
  rw [←run_add,show run x (t+i) (c+↑t)=frame x (t+i) (c-↑i) by
    rw [frame,show c-↑i+↑(t+i)=c+↑t by omega],Ruler.add,frame,Int.sub_add_cancel]

theorem relative (x : Row) (t : Nat) (c : Int) :
    Knock (run x t) (c+↑t) ↔ Knock (frame x t) c := by
  simp only [Knock,FirstRight,shiftRun,show c+1+↑t=c+↑t+1 by omega]

theorem ahead (q : Panel) (j : Nat) : j+2≤q.distance (j+1) := by
  have a := Copper.spacing q 0 (j+1)
  rw [Nat.zero_add] at a
  have := (q.geometry 0).1;omega

theorem receive (q : Panel) (j n : Nat) (u : Tape) :
    Knock (frame (q.deck j (render u)) (test q j n)) (site q (j+1)) ↔
      u.head?=some none := by
  have a := readout q j n u
  have l := ahead q j
  rw [twoTicks q (j+1) a.1 (by omega)]
  · exact a.2.1
  intro h
  have e := a.2.1.mp h
  rcases u with _|⟨_|b,v⟩
  · contradiction
  · obtain ⟨i,z,g⟩ := positive q j n ([true,true,false]++render v)
    exact (Copper.reach q _ (j+1) _ g z).2.2.2
  cases e

variable (p : Target) (w : Word)

def startTime (m t n : Nat) := t+test (panel (target p).prog) (12*m) n

def center (m t n : Nat) :=
  site (panel (target p).prog) (12*m+1)+↑(startTime p m t n)

def Ring (m t n : Nat) :=
  Knock (run (input p w) (startTime p m t n)) (center p m t n)

theorem link {m t : Nat} (h : At p w (4*m) t) (n : Nat) :
    Ring p w m t n ↔ SeenAt p w m t n := by
  obtain ⟨j,u,e⟩ := packets p w m
  have b : (after (start p w) (4*m)).tape=render u := by rw [e];rfl
  rw [Ring,center,relative,startTime,Ruler.add,atPacket p w h,b,
    receive,emitted p w h b]

theorem quietStart {m t : Nat} (h : At p w (4*m) t) (n : Nat) :
    let x := run (input p w) (startTime p m t n)
    let c := center p m t n
    ∃ d≥6*m, FirstRight x c d ∧ ∀ i≤d, run x i c=false := by
  obtain ⟨j,u,e⟩ := packets p w m
  let q := panel (target p).prog
  have b : (after (start p w) (4*m)).tape=render u := by rw [e];rfl
  have g := ahead q (12*m)
  have z : q.clear (12*m+1) (frame (input p w) (startTime p m t n))=true := by
    rw [startTime,Ruler.add,atPacket p w h,b];exact (readout q _ _ _).1
  have k := clocked q _ z (by omega)
  refine ⟨opening q (12*m+1),by unfold opening;omega,?_⟩
  simpa only [FirstRight,shiftRun,center,q,Int.add_right_comm] using k

theorem detectsRing (n : Nat) :
    Halts next p.marked (initial p.prog w) ↔
      ∀ b, ∃ m≥b, ∃ t, At p w (4*m) t ∧ Ring p w m t n := by
  rw [recurring p w n]
  constructor
  · intro h b
    obtain ⟨m,l,t,g,f⟩ := h b
    exact ⟨m,l,t,g,(link p w g n).mpr f⟩
  intro h b
  obtain ⟨m,l,t,g,f⟩ := h b
  exact ⟨m,l,t,g,(link p w g n).mp f⟩

end Rule30.Rotor.Front.Pair.Compass.CopperGuard
