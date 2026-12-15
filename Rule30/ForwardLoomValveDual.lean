import Rule30.ForwardLoomLive
import Rule30.ForwardLoomValvePulse

/-! Two receivers on the same autonomous run. A second encoder
parameter is allowed to move the closure. On exact coincidence,
the would-be report fails by one cell and never recurs. -/
namespace Rule30.ForwardLoom.Valve
open Rotor.Front.Pair.Compass.Queue.Flare
open Relay (depth tape)

variable {x : Row} {n d t : Nat}

theorem advance (h : Armed x (site (n+1))) (t : Nat) :
    first (east x) t ↔ first x (t+26) := by
  rw [(raise h).time,h.time]
  simp only [firstLow,pair]
  constructor
  · rintro ⟨j,e,b⟩
    exact ⟨j,e,by dsimp [flightTime] at *;omega⟩
  rintro ⟨j,e,b⟩
  exact ⟨j,e,by dsimp [flightTime] at *;omega⟩

def date (t : Nat) := 179+209*t

theorem candidate (m : Nat) :
    first (east (Relay.code.row (tape m true))) (date (depth m)) := by
  apply (advance (n:=10) (start m true) _).mpr
  rw [show date (depth m)+26=205+209*depth m by dsimp [date];omega]
  exact Relay.firstHit _

theorem simultaneous (m : Nat) :
    let x := Relay.code.row (tape m true)
    let t := date (depth m)
    probe.fires (run x t) ∧ run (join x t) t=Copy.flip (run x t) 11 ∧
    ¬probe.eventually (join x t) ∧ At (join x (t+11)) t := by
  have h := raise (n:=10) (start m true)
  have z := tie h (by dsimp [aligned,date];omega) (candidate m)
  exact ⟨z.1,z.2.1,z.2.2,precedence h (by dsimp [aligned,date];omega)
    (candidate m) (by omega)⟩

theorem live (m : Nat) (b : Bool) :
    Live (code.row (tape m b)) 10 (delay (depth m)) := by
  rw [placed]
  exact ⟨_,start m b,by dsimp [aligned,delay];omega,rfl⟩

theorem early (m : Nat) : At (code.row (tape m true)) (date (depth m)) := by
  rw [placed]
  exact precedence (raise (n:=10) (start m true)) (by dsimp [aligned,delay];omega)
    (candidate m) (by dsimp [date,delay];omega)

theorem contactTime (m : Nat) :
    firstLow (code.row (tape m true)) (site 11) (19*depth m-10) := by
  obtain ⟨k,q,e,_⟩ := ((live m true).time _).mp (early m)
  rw [show 19*depth m-10=k by dsimp [date,flightTime] at e;omega]
  exact q

theorem never (m : Nat) : ¬probe.eventually (code.row (tape m false)) := by
  rw [placed,initial,heard (n:=10) (start m false) (by dsimp [aligned,delay];omega)]
  rintro ⟨k,g,_⟩
  exact Relay.suppressed m ((Prefix.hears _).mpr ((start m false).heard.mpr ⟨k,g⟩))

theorem dual (m : Nat) (b : Bool) :
    Halts CTS.next Relay.target.marked (Relay.start (tape m b)) ↔
    probe.eventually (code.row (tape m b)) := by
  rw [exact_halt,branches]
  cases b
  · exact ⟨fun f => by contradiction,fun f => False.elim (never _ f)⟩
  exact ⟨fun _ => ⟨_,(early m).1⟩,fun _ => rfl⟩

theorem shifted (h : Armed x (site (n+1))) (a : aligned (n+1) (d+1))
    (f : first (run x 1) t) (b : d+26≤t) :
    ¬probe.eventually (join (run x 1) d) := by
  have g : first x (t+1) := by
    rw [Nat.add_comm]
    unfold first
    rw [run_add]
    exact ⟨f.1,by
      intro s hs
      cases s with
      | zero => exact h.1.quiet (by dsimp [site];omega) (by dsimp [site];omega)
      | succ s => rw [Nat.add_comm,run_add];exact f.2 s (by omega)⟩
  have u : first (east x) (t-25) := by
    rw [advance h,show t-25+26=t+1 by omega]
    exact g
  have q := exclude (raise h) a (fun j hj => u.2 j (by omega))
  have z : Clear x (d+1) :=
    field (t:=0) (raise h) a (by omega) (fun j hj => False.elim (by omega))
  rintro ⟨s,r⟩
  apply q
  refine ⟨1+s,?_⟩
  rw [run_add]
  change probe.fires (run (step (join x (d+1))) s)
  rw [z.next]
  exact r

theorem indispensableBoth (m : Nat) :
    ¬probe.eventually (changed m) ∧ ¬Prefix.alarm.eventually (changed m) := by
  refine ⟨?_,fun g => indispensable m ((Prefix.hears _).mp g)⟩
  rw [edited]
  have h := Rounds.armed (8*depth m) (y:=0x370093e9f4fc78) (by decide)
  have z := (Relay.difference (8*depth m) m).2
  rw [Relay.predecessor] at z
  rw [show 8*depth m=8*depth m-1+1 by dsimp [depth];omega] at h z ⊢
  exact shifted h (by dsimp [aligned,remaining,depth];omega) z
    (by dsimp [remaining,depth];omega)

end Rule30.ForwardLoom.Valve
