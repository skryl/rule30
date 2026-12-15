import Rule30.CompassBellCrestTempoGateCycle

namespace Rule30.HiddenTile.Difference.Pivot.Tempo.Gate
open Restart (under realized Past)
open Turn (Present path pathStep)
open Port (port dock contact extent center)

def pin (t : Nat) := (210331 >>> (2*t))%4
def socket (n : Nat) : Row := fun i =>
  if i<port n-10 then under pin (port n) 10 (dock false true n) i
  else (675:Nat).testBit (i-(port n-10)).toNat
def start (s : Bool) := (20,2^10*word s+675)

theorem exit (s : Bool) :
    (∀t : Fin 10,2≤(path (start s) t.val).1 ∧
      (path (start s) t.val).2%4=pin t.val) ∧
    1≤(path (start s) 10).1 ∧
      (path (start s) 10).2.testBit 0=s := by
  cases s <;> decide +kernel

variable {x : Row} {n : Nat} {s : Bool}

theorem socketStep (a : Strip x (port n) 10 (word s)) (b : ∀i<port n,x i=socket n i) :
    Port.Final (run x (10+69)) false true n s := by
  have w : Present x (port n-10) 0 (start s) := by
    rw [Present,Ruler.origin]
    have h : Strip x (port n-10) 10 675 := by
      intro i hi
      rw [b _ (by omega),socket,if_neg (by omega),
        show (port n-10+↑i-(port n-10)).toNat=i by omega]
    exact Pace.join (l:=10) h a (by decide)
  have r := pathStep w 10
  rw [Present] at r
  have g := (r 0 (exit s).2.1).trans (exit s).2.2
  rw [Ruler.frame,show port n-10+↑(0:Nat)+↑(10:Nat)=port n by omega] at g
  rw [run_add,←g]
  apply Port.docked
  apply realized (t:=0) (d:=10) (c:=pin)
  · intro i hi
    rw [run,b _ (by omega),socket,if_pos (by omega)]
  intro t ht
  rw [Nat.zero_add,show port n-↑(10:Nat)-↑(0:Nat)=port n-10 by omega]
  obtain ⟨u,v⟩ := (exit s).1 ⟨t,ht⟩
  have f := pathStep w t
  rw [Present] at f
  exact f.trim u v

theorem lower (n : Nat) : Past (socket n) (Restart.base (extent n 10)) := by
  have z := (Port.lower false true n).underneath
    (show Restart.base (extent n 0)≤port n by unfold Restart.base port center;omega) pin 10
  rw [show Restart.base (extent n 10)=Restart.base (extent n 0)-4*↑(10:Nat) by
    unfold Restart.base extent contact;omega]
  intro i hi
  rw [socket,if_pos (by unfold Restart.base at hi;unfold port center;omega)]
  exact z _ hi

end Rule30.HiddenTile.Difference.Pivot.Tempo.Gate
