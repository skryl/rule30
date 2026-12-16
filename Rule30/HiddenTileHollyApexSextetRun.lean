import Rule30.HiddenTileHollyApexSextetCode
import Rule30.TagRelayApexBeaconLongRun

/-! A six-cell initial port. At tick 679 the fixed site +472 gives
the classifier bit, and a moving packet lands at +170 at tick 1408. -/
namespace Rule30.TagRelay.Apex.Bank.Sextet
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open HiddenTile.Ivy.Bud (Stored)
open Fir (view)
open Beacon.Long (test)
set_option maxRecDepth 6000
set_option maxHeartbeats 14000000

def cycleCmd : Rule30.TagRelay.Sixteen.Switch.Program := [.spin 35]
def period := 20569
def program : Stream.Program := fun _ => Bridge.command cycleCmd
def chain := Stream.tape program 0
def wire := supply (Lift.supply chain)
def seed (r : Row) (v : Six) : Row := fun j =>
  if j<0 then wire j else if j<952 then (stamp v).testBit j.toNat else r (j-952)
def board (r : Row) (v : Six) := view (seed r v) (-656)
def start := 1851
def arrival (k : Nat) := start+period*k
def initial (v : Six) := Lift.arrive (arrive v)
def state (v : Six) := Stream.state program (initial v)

def read (x : Row) := [x 666,x 667,x 663,x 660,x 661,x 658]

theorem pins (r : Row) (v : Six) : read (board r v)=bits v := by
  change [(stamp v).testBit 10,(stamp v).testBit 11,(stamp v).testBit 7,
    (stamp v).testBit 4,(stamp v).testBit 5,(stamp v).testBit 2]=bits v
  decide +revert +kernel

theorem unchanged (r : Row) (v w : Six) (j : Int)
    (a : j≠666) (b : j≠667) (c : j≠663) (d : j≠660) (e : j≠661) (f : j≠658) :
    board r v j=board r w j := by
  rw [board,board,view,view,seed,seed]
  split
  · rfl
  split
  · by_cases l : (-656+j).toNat < 40
    · have h : ∀z : Six,∀k : Fin 40,k.val≠10 → k.val≠11 → k.val≠7 →
          k.val≠4 → k.val≠5 → k.val≠2 →
          (stamp z).testBit k.val=(stamp 0).testBit k.val := by decide +kernel
      have u (z : Six) := h z ⟨_,l⟩ (by dsimp;omega) (by dsimp;omega) (by dsimp;omega)
        (by dsimp;omega) (by dsimp;omega) (by dsimp;omega)
      exact (u v).trans (u w).symm
    have h : ∀z : Six,stamp z<2^40 := by decide +kernel
    have u (z : Six) := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (h z)
      (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_lt l)))
    exact (u v).trans (u w).symm
  rfl

theorem staged (r : Row) (v : Six) : Stored (seed r v) wire 952 (stamp v) := by
  constructor
  · intro j h;rw [seed,if_pos h]
  intro i h
  rw [seed,if_neg (by omega),if_pos (by omega),Int.zero_add]
  rfl

theorem ready (r : Row) (v : Six) :
    run (board r v) 679 472=marked v ∧
    Holly.Home.Four.Store (view (run (board r v) 1408) 170) (Lift.supply chain) (arrive v) := by
  obtain ⟨h,b⟩ := captured (y:=Lift.supply chain) (staged r v)
  rw [board,Fir.view_run,Fir.view_run]
  refine ⟨h,?_⟩
  have e : view (view (run (seed r v) 1408) (-656)) 170 =
      view (run (seed r v) 1408) (-486) := by
    funext j;rw [view,view,view,show (-656:Int)+(170+j)= -486+j by omega]
  rwa [e]

theorem early (r : Row) (v : Six) :
    run (board r v) 679 472=true ↔ ∃t,atPop v t=[] := by rw [(ready r v).1,exact]

theorem relay (r : Row) (v : Six) :
    run (board r v) 1408 188=run (board r v) 679 472 := by
  have h := (ready r v).2
  have d : 18<Holly.Home.Four.span (arrive v) :=
    (by decide : ∀i : Nibble,18<Holly.Home.Four.span i) _
  have q := h.word 18 d
  rw [view] at q
  rw [(ready r v).1]
  exact q.symm.trans (by rw [arrive];cases marked v <;> rfl)

theorem enters (r : Row) (v : Six) :
    Ready (run (board r v) start) (Stream.tape program 0) (initial v) := by
  have z := Lift.landed (ready r v).2
  have e : view (run (view (run (board r v) 1408) 170) 443) (-170)=
      run (board r v) start := by
    funext k
    rw [Fir.view_run,←run_add,view,view,start]
    congr 1;omega
  rw [e] at z
  exact z

end Rule30.TagRelay.Apex.Bank.Sextet
