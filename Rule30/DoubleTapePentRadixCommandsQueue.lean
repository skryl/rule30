import Rule30.DoubleTapePentRadixCommandsRun

/-! The cyclic source supplies rule words only. Its changing queue is
read at all three full command windows. The alarm still covers every
tick of the evolution. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Commands
open Queue (Fits input tape)
open Ivy.Fifo (Word line cursor)
open Hub (first second third)

def Loaded (x : Row) (p : CTS.Program) (w : Word) := Ready x (Ivy.Fifo.table p) 0 (input w)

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
  have h := Station.Ready.after g k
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

theorem Loaded.scan (g : Loaded x p w) (a : Fits p w) (k : Nat) :
    let y := orbit x k
    let v := line p w k
    IssuedScan y (Ivy.Fifo.table p) k (v.head?.getD false) (v[1]?.getD false)
      (v[2]?.getD false) ∧
    run y 64452 2354=(v.head?.getD false && !(Ivy.Fifo.table p k).isEmpty) ∧
    (run y 65778 1742,run y 67104 1130,run y 68430 518)=Seven.Bits (line p w (k+1)) := by
  have r := g.after a k
  have h := r.scan
  have t := r.round.branch.value
  have d := r.output
  rw [Seven.update,a k,←Ivy.Fifo.tick] at d
  rw [Seven.enable] at t
  dsimp only
  rw [t,d.1,d.2.1,d.2.2]
  simp only [Seven.Bits,first,second,third,(a k).bits.1,(a k).bits.2.1,(a k).bits.2.2,
    (a (k+1)).bits.1,(a (k+1)).bits.2.1,(a (k+1)).bits.2.2,Bool.not_not] at h ⊢
  refine ⟨h,?_,?_⟩ <;> first | rfl | exact True.intro

theorem Loaded.generated (g : Loaded x p w) (a : Fits p w) (k : Nat) :
    IssuedScan (orbit x (k+1)) (Ivy.Fifo.table p) (k+1)
      (run x (period*k+65778) 1742) (run x (period*k+67104) 1130)
      (run x (period*k+68430) 518) := by
  rw [orbit,Nat.mul_succ,run_add,run_add,run_add,run_add]
  exact (g.after a k).relay

end Rule30.HiddenTile.Holly.Home.Radix.Commands
