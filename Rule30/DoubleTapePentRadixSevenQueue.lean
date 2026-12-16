import Rule30.DoubleTapePentRadixSevenLink
import Rule30.HiddenTileHollySix

/-! The source is the project's ordinary cyclic tag machine on the
eight-tape Holly domain. Each rule has a fixed block independent of
the input, every rule executes on live data, and outputs become next
inputs without an external clock or a row replacement. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Seven
open Queue (Fits input tape)
open Ivy.Fifo (Word line cursor)
open Hub (first second third)

def Loaded (x : Row) (p : CTS.Program) (w : Word) := Ready x (Ivy.Fifo.table p) 0 (input w)
def Bits (w : Word) := (w.head?.getD false, w[1]?.getD false, w[2]?.getD false)

variable {x : Row} {p : CTS.Program} {w : Word}

theorem cyclic (p : CTS.Program) : Station.Repeats (stream (Ivy.Fifo.table p)) 0 p.size := by
  refine ⟨p.positive,fun k _ => ?_⟩
  have e : cursor p (k+p.size)=cursor p k := Fin.ext (Nat.add_mod_right _ _)
  rw [stream,stream,Ivy.Fifo.table,Ivy.Fifo.table,e]

theorem feed (p : CTS.Program) : Station.maps (stream (Ivy.Fifo.table p))=Queue.feed p := rfl

theorem installation (p : CTS.Program) : ∃e : Encoding,∀w,Loaded (e.row w) p w :=
  Station.periodic (cyclic p)

theorem Loaded.after (g : Loaded x p w) (a : Fits p w) (k : Nat) :
    Ready (orbit x k) (Ivy.Fifo.table p) k (input (line p w k)) := by
  have h := Ready.after g k
  rwa [Nat.zero_add,feed,Queue.stateAt a] at h

theorem Loaded.spatial (g : Loaded x p w) (a : Fits p w) (t : Nat) :
    detector.fires (run x t) ↔ ∃k,t=anchor k ∧ line p w k=[] := by
  rw [Station.Ready.spatial g,feed]
  apply exists_congr
  intro k
  rw [Queue.stateAt a,(a k).empty]

theorem Loaded.vertical (g : Loaded x p w) (a : Fits p w) (t : Nat) :
    found x t ↔ ∃k,t=anchor k ∧ line p w k=[] := by
  rw [Station.Ready.vertical g,feed]
  apply exists_congr
  intro k
  rw [Queue.stateAt a,(a k).empty]

theorem Loaded.heartbeat (g : Loaded x p w) (a : Fits p w)
    (q : ∀k,line p w k≠[]) (t : Nat) :
    run x (t+period*p.size) sensor=run x t sensor := by
  apply Station.Ready.forever g (cyclic p) _ t
  intro k
  rw [feed,Queue.stateAt a,ne_eq,(a k).empty]
  exact q k

theorem Loaded.pins (g : Loaded x p w) (a : Fits p w) (k : Nat) :
    let old := line p w k
    let new := line p w (k+1)
    let v := Ivy.Fifo.table p k
    Pins (orbit x k) (input old) (old.head?.getD false && !v.isEmpty) (input new) := by
  have h := (g.after a k).round.seven
  have e : first (input (line p w k))=(line p w k).head?.getD false := by
    rw [first,(a k).bits.1,Bool.not_not]
  rw [enable,e,update,a k,←Ivy.Fifo.tick] at h
  exact h

theorem Loaded.observe (g : Loaded x p w) (a : Fits p w) (k : Nat) :
    let y := orbit x k
    (run y 60474 4190,run y 61800 3578,run y 63126 2966)=Bits (line p w k) ∧
    run y 64452 2354=((line p w k).head?.getD false && !(Ivy.Fifo.table p k).isEmpty) ∧
    (run y 65778 1742,run y 67104 1130,run y 68430 518)=Bits (line p w (k+1)) := by
  have h := g.pins a k
  obtain ⟨s,t,u,v,b,c,d⟩ := h
  dsimp only
  rw [s,t,u,v,b,c,d]
  simp only [Bits,first,second,third,(a k).bits.1,(a k).bits.2.1,(a k).bits.2.2,
    (a (k+1)).bits.1,(a (k+1)).bits.2.1,(a (k+1)).bits.2.2,Bool.not_not,true_and]

theorem Loaded.branch (g : Loaded x p w) (a : Fits p w) (k : Nat) (t : Bool) :
    let y := switched (orbit x k) t
    let out := input ((line p w k).tail ++ if t then Ivy.Fifo.table p k else [])
    Display (run y 1326) 1742 out ∧
    Ready (run y 5085) (Ivy.Fifo.table p) (k+1) out ∧ Consumed (run y 5085) out := by
  have h := (g.after a k).changeBranch t
  dsimp only at h
  rw [result,a k] at h
  exact h

def Related (p : CTS.Program) (c : CTS.Config p) (x : Row) :=
  ∃u z k,Fits p u ∧ Loaded z p u ∧ c=Ivy.Fifo.config p u k ∧ x=orbit z k

def simulation (p : CTS.Program) : Simulation (@CTS.next p) (@CTS.halted p) detector where
  Rel := Related p
  finish := by
    rintro _ _ ⟨u,z,k,a,g,rfl,rfl⟩ h
    refine ⟨965,?_⟩
    rw [orbit,←run_add]
    exact (g.spatial a _).mpr ⟨k,rfl,h⟩
  advance := by
    rintro _ _ ⟨u,z,k,a,g,rfl,rfl⟩ h
    refine ⟨period,by decide,⟨u,z,k+1,a,g,(Ivy.Fifo.config.succ p u k).symm,?_⟩,?_⟩
    · rw [orbit,orbit,Nat.mul_succ,run_add]
    intro j l b
    rw [orbit,←run_add,g.spatial a] at b
    obtain ⟨s,e,q⟩ := b
    have r : k=s := by unfold anchor period at *;omega
    exact h (r.symm ▸ q : line p u k=[])

theorem domain (p : CTS.Program) :
    ∃e : Encoding,∀w,Fits p w → (simulation p).Rel (CTS.initial p w) (e.row w) := by
  obtain ⟨e,g⟩ := installation p
  exact ⟨e,fun u a => ⟨u,e.row u,0,a,g _,rfl,rfl⟩⟩

end Rule30.HiddenTile.Holly.Home.Radix.Seven
