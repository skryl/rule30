import Rule30.TagRelayApexReceiver
import Rule30.TagRelayApexCrossChart
import Rule30.TagRelayApexCrossLand
import Rule30.HiddenTileHollyFourMemory

/-! Change alphabet from the sixteen-phase Holly register to the
sixteen-state Four store without a guard. A single western input
implements every branch and releases an arbitrary continuation. -/
namespace Rule30.TagRelay.Apex.Cross
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home.Four (Nibble Store shiftBy carry)
open HiddenTile.Holly.Home.Sixteen (Ready)
open Routing.Op (LeftEq)
open Rule30.Packet (Has)
open Fir (view)

def issue (n : Nat) (y : Row) := route reader n (supply y)

variable {x y : Row} {i : Nibble} {n : Nat}

theorem aligned : reader.Align := by unfold Receiver.Align;decide +kernel

theorem message_at (g : Ready x (issue n y) i) (l : 148≤n) :
    LeftEq (view (run x (3411+10*n)) (↑n-1150)) (supply y) ∧
    Has (view (run x (3411+10*n)) (↑n-1150)) 0 38 (message i) := by
  have p := received (r:=reader) (y:=supply y) g l aligned quiet (recognized i)
  have a : reader.width=1518 := rfl
  have b : reader.ticks=1249 := rfl
  rwa [a,b,show 2162+10*n+1249=3411+10*n by omega,
    show (n:Int)-881-↑(1518:Nat)+↑(1249:Nat)=↑n-1150 by omega] at p

theorem arrived (g : Ready x (issue n y) i) (l : 148≤n) :
    Store (view (run x (3581+10*n)) (↑n-1229)) y (arrive i) := by
  have v := message_at g l
  have w := landed v.1 v.2
  have f : view (run (view (run x (3411+10*n)) (↑n-1150)) 170) (-79)=
      view (run x (3581+10*n)) (↑n-1229) := by
    funext j
    rw [Fir.view_run,←run_add,view,view,view]
    congr 1 <;> omega
  rwa [f] at w

theorem rotate {k : Nat} (g : Ready x (issue (1229+6*k) (carry k y)) i) :
    Store (run x (15871+73*k)) y (shiftBy (arrive i) k) := by
  have c := Home.Four.loop (k:=k) (y:=y) (arrived g (by omega))
  have f : Recurrent.frame (view (run x (3581+10*(1229+6*k))) (↑(1229+6*k:Nat)-1229)) k=
      run x (15871+73*k) := by
    funext j
    rw [Recurrent.frame,Fir.view_run,←run_add,view]
    congr 1 <;> omega
  rwa [f] at c

theorem returned (g : Ready x (issue 1229 y) i) : Store (run x 15871) y (arrive i) := by
  have c := arrived g (by omega)
  have f : view (run x (3581+10*1229)) (↑(1229:Nat)-1229)=run x 15871 := by
    funext j
    rw [view,show (↑(1229:Nat):Int)-1229+j=j by omega]
  rwa [f] at c

end Rule30.TagRelay.Apex.Cross
