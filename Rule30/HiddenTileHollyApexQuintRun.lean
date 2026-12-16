import Rule30.HiddenTileHollyApexQuintMachine

/-! The only initial differences needed are the five ordinary cells
listed by pins. Nothing is supplied or observed to steer the run. -/
namespace Rule30.TagRelay.Apex.Bank.Quint
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open HiddenTile.Ivy.Bud (Stored)
open Fir (view)
open Rule30.TagRelay.Sixteen.Switch (ticks execute)
open Beacon.Long (test)
set_option maxRecDepth 6000
set_option maxHeartbeats 15000000

def chain := Stream.tape program 0
def wire := supply (Rule30.TagRelay.Sixteen.Switch.issue adapter (Lift.supply chain))
def seed (r : Row) (v : Five) : Row := fun j =>
  if j<0 then wire j else if j<32 then (stamp v).testBit j.toNat else r (j-32)
def board (r : Row) (v : Five) := view (seed r v) (-29318)
def start := 70296
def arrival (k : Nat) := start+period*k

def read (x : Row) := [x 29322,x 29323,x 29325,x 29321,x 29320]

theorem pins (r : Row) (v : Five) : read (board r v)=bits v := by
  change [(stamp v).testBit 4,(stamp v).testBit 5,(stamp v).testBit 7,
    (stamp v).testBit 3,(stamp v).testBit 2]=bits v
  decide +revert +kernel

theorem unchanged (r : Row) (v w : Five) (j : Int)
    (a : j≠29322) (b : j≠29323) (c : j≠29325) (d : j≠29321) (e : j≠29320) :
    board r v j=board r w j := by
  rw [board,board,view,view,seed,seed]
  split
  · rfl
  split
  · have h : ∀z : Five,∀k : Fin 32,k.val≠4 → k.val≠5 → k.val≠7 → k.val≠3 → k.val≠2 →
        (stamp z).testBit k.val=(stamp 0).testBit k.val := by decide +kernel
    have u (z : Five) := h z ⟨(-29318+j).toNat,by omega⟩ (by dsimp;omega) (by dsimp;omega)
      (by dsimp;omega) (by dsimp;omega) (by dsimp;omega)
    exact (u v).trans (u w).symm
  rfl

theorem staged (r : Row) (v : Five) : Stored (seed r v) wire 32 (stamp v) := by
  constructor
  · intro j h;rw [seed,if_pos h]
  intro i h
  rw [seed,if_neg (by omega),if_pos (by omega),Int.zero_add]
  rfl

theorem enters (r : Row) (v : Five) :
    Ready (run (board r v) start) (Stream.tape program 0) (initial v) := by
  let x := seed r v
  have p := captured (y:=Rule30.TagRelay.Sixteen.Switch.issue adapter (Lift.supply chain))
    (staged r v)
  have z := Lift.landed (execute adapter p)
  have e : view (run (view (run (view (run x 234) (-108)) (ticks adapter))
      (-↑(Rule30.TagRelay.Sixteen.Switch.distance adapter))) 443) (-170)=
      run (board r v) start := by
    funext k
    rw [length.1,length.2,Fir.view_run,Fir.view_run,←run_add,Fir.view_run,←run_add,
      board,Fir.view_run,view,view,view,view,start]
    congr 1 <;> omega
  rw [e,translate] at z
  exact z

theorem visit (r : Row) (v : Five) (k : Nat) :
    Ready (run (board r v) (arrival k)) (Stream.tape program k) (state v k) := by
  have h := Stream.resume (enters r v) k
  rw [clock,←run_add] at h
  exact h

theorem observed (r : Row) (v : Five) (k : Nat) :
    run (board r v) (arrival k+2115) sensor=true ↔ atPop v (date k)=[] := by
  have z := Beacon.Long.frame (enters r v) fits k
  rw [clock,←run_add] at z
  obtain ⟨d,h,_,_,p⟩ := z
  rw [arrival,run_add,p _ (by unfold Beacon.Long.length at h;omega),
    (by decide +kernel : ∀i : Nibble,Fixed.tone i 2115=true ↔ i=5)]
  exact flag v k

theorem after (r : Row) (v : Five) (t : Nat) :
    test 56 false (board r v) (start+t) ↔
      ∃k,t=period*k+2109 ∧ atPop v (date k)=[] := by
  rw [Beacon.Long.shift,Beacon.Long.stream (enters r v) fits]
  apply exists_congr
  intro k
  rw [clock]
  exact and_congr_right (fun _ => flag v k)

end Rule30.TagRelay.Apex.Bank.Quint
