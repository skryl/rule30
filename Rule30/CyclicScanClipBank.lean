import Rule30.CyclicScanClipFIFO

/-! Both pending values occupy sites +1 and −3 at each commitment. Those two positions are simultaneously assignable without changing any other site. Idle visits preserve both with fixed polarity and order. -/
namespace Rule30.CyclicScan.Clip
open ForwardLoom.Braid
open Twin (Bits Update after)
open Routing (Op)
open Routing.Op (LeftEq Pins readied)
open Packet (Has evolve agree)
open Plan.Packed (join pack pack_lt pack_bit)
set_option Elab.async false

def bank (live : Bool) (u : Bits) : Bits :=
  if live then u else (!u.2,!u.1)
def setBoth (r : Row) (v : Bits) := edit (edit r 1 v.1) (-3) v.2
def writeBoth (x : Row) (live : Bool) (u : Bits) := setBoth (run x 17) (bank live u)
def advance (x : Row) (live : Bool) (u : Bits) := run (writeBoth x live u) 13155

variable {x y : Row} {live : Bool} {m j : Nat} {z : Bits}

theorem relation (live : Bool) (z : Bits) :
    raw live z=bank live (rotate live z) ∧ action live (bank live z)=store z := by
  rcases z with ⟨a,b⟩
  cases a <;> cases b <;> cases live <;> decide

theorem display (h : Active live x y z) :
    let u := bank live (rotate live z)
    run x 17 1=u.1 ∧ run x 17 (-3)=u.2 := by
  have g := ordinary (live:=live) (z:=z) (y:=tail live y) h
  rw [(relation live z).1] at g
  exact ⟨g.2.atCells.1,g.2.atCells.2.1⟩

theorem separateCells (x : Row) (u : Bits) :
    setBoth x u 1=u.1 ∧ setBoth x u (-3)=u.2 ∧
    ∀i,i≠1 → i≠ -3 → setBoth x u i=x i := by
  refine ⟨by simp [setBoth,edit],by simp [setBoth,edit],fun i a b => ?_⟩
  simp [setBoth,edit,Ne.symm a,Ne.symm b]

theorem intact (h : Active live x y z) :
    writeBoth x live (rotate live z)=run x 17 := by
  obtain ⟨a,b⟩ := display h
  funext j
  simp only [writeBoth,setBoth,edit]
  split
  · subst j;exact b.symm
  split
  · subst j;exact a.symm
  rfl

theorem reset (h : Active live x y z) (u : Bits) :
    Twin.Station (advance x live u) y (store u) := by
  let v := bank live u
  have g := ordinary (live:=live) (z:=z) (y:=tail live y) h
  have p : Twin.Station (view (writeBoth x live u) (-9)) (tail live y) v := by
    have e : view (writeBoth x live u) (-9)=edit (edit (commit x) 10 v.1) 6 v.2 := by
      funext i
      simp only [writeBoth,setBoth,v,edit,commit,after,view,
        show (1:Int)= -9+i ↔ 10=i by omega,show (-3:Int)= -9+i ↔ 6=i by omega]
    rw [e]
    exact (g.high v.1).low v.2
  have r := lands p
  have e : after (view (writeBoth x live u) (-9)) 13155 9=advance x live u := by
    funext i
    rw [advance,after,view_run,view,view]
    congr 1
    omega
  rw [e] at r
  rw [←(relation live u).2]
  exact r

theorem At.bankRead (h : At x m j z) :
    let v := bank (active m j) (rotate (active m j) z)
    run x 17 1=v.1 ∧ run x 17 (-3)=v.2 :=
  display h.prepared

theorem At.write (h : At x m j z) (u : Bits) :
    At (advance x (active m j) u) m (j+1) u :=
  reset h.prepared u

end Rule30.CyclicScan.Clip
