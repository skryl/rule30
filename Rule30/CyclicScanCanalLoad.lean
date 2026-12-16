import Rule30.CyclicScanCanalRoute
import Rule30.CyclicScanGateWrite

/-! A general handoff from a FIFO scan to arbitrary western
material with just one zero guard. Stock bit 29 of the Coupler is
zero, so the raw survival bit itself is the active-low contact. -/
namespace Rule30.CyclicScan.Canal
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

open HiddenTile.Restart (under)
open HiddenTile.Register (drive)
open Ruler (frame)

def load (w : Input) (a : Int) (y : Row) : Row := fun i =>
  if i<a+Gate.lip w.length then under drive (a-1) (Gate.stage w.length) y i
  else raw w (i+147-a)

theorem above (w : Input) (a : Int) (y : Row) (t : Nat) (i : Int)
    (l : a+Gate.lip w.length≤i) :
    frame (load w a y) t i=frame (raw w) t (i+147-a) := by
  induction t generalizing i with
  | zero => rw [Ruler.origin,Ruler.origin,load,if_neg (by omega)]
  | succ t ih =>
    rw [HiddenTile.advance,HiddenTile.advance,ih _ l,ih _ (by omega),ih _ (by omega),
      show i+1+147-a=i+147-a+1 by omega,show i+2+147-a=i+147-a+2 by omega]

theorem clocked (w : Input) (a : Int) (y : Row) (t : Nat) (h : t<Gate.stage w.length) :
    HiddenTile.Strip (frame (load w a y) t) (a+Gate.lip w.length) 2 (drive t) := by
  intro i hi
  rw [above _ _ _ _ _ (by omega),show a+Gate.lip w.length+↑i+147-a=
    Gate.lip w.length+↑i+147 by omega,←Gate.above w false false false _ _ (by omega)]
  exact Gate.clocked w false false false _ h i hi

theorem handoff (w : Input) (a : Int) (y : Row) :
    let z := run (load w a y) (Gate.stage w.length)
    (∀ i<a-1, z i=y i) ∧ z (a-1)=false ∧ z a=Gate.survives w := by
  let s := Gate.stage w.length
  have f : a-1-↑s=a+Gate.lip w.length := by unfold s Gate.lip Gate.write;omega
  have z := HiddenTile.Restart.realized (x:=load w a y) (y:=y)
    (j:=a-1) (c:=drive) (d:=s) (t:=0) (by
      intro i l;rw [run,load,if_pos (by omega)]) (by
      intro r l;rw [Nat.zero_add,Int.natCast_zero,Int.sub_zero,f];exact clocked _ _ _ _ l)
  rw [Nat.zero_add] at z
  have u (i : Int) (l : a-1≤i) :
      run (load w a y) s i=run (Gate.row w false false false) s (i-a) := by
    have p := above w a y s (i-↑s) (by omega)
    rw [show i-↑s+147-a=i-a-↑s+147 by omega,
      ←Gate.above w false false false _ _ (by omega),frame,frame,Int.sub_add_cancel,
      Int.sub_add_cancel] at p
    exact p
  dsimp only
  refine ⟨z,?_,?_⟩
  · rw [u _ (by omega),show a-1-a= -1 by omega]
    exact (Gate.exposed w _ _ _).1
  rw [u _ (by omega),Int.sub_self]
  exact (Gate.exposed w _ _ _).2

def setup (w : Input) (n : Nat) := load w (contact n) (Coupler.install (base n) false)

theorem panel (w : Input) (n : Nat) :
    let z := run (setup w n) (Gate.stage w.length)
    Coupler.Panel z (base n) ∧ z (contact n)=Gate.survives w := by
  obtain ⟨l,f,e⟩ := handoff w (contact n) (Coupler.install (base n) false)
  refine ⟨(Coupler.panel (base n) false).free ?_,e⟩
  intro i hi
  by_cases h : i<contact n-1
  · exact l _ h
  rw [show i=contact n-1 by unfold contact at *;omega,setup,f,
    show contact n-1=base n+1+↑(29:Nat) by unfold contact;omega,
    ←(Coupler.panel (base n) false).2 29 (by decide)]
  decide

end Rule30.CyclicScan.Canal
