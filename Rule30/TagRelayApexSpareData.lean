import Rule30.TagRelayApexSpareRun

/-! One periodic installation per cyclic script. Decode the full current source queue from four raw register taps with the known script cursor. -/
namespace Rule30.TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

open HiddenTile
open HiddenTile.Holly.Home.Four (Store)
open Fir (view)
open Guardian (Mode)
open Bridge (compile output script)
namespace Repeater.Spare
open Clear (live)
open Rule30.TagRelay.Sixteen.Switch (Table)
set_option maxRecDepth 6000
set_option maxHeartbeats 1300000
variable {x y : Row} {n k : Nat} {i : Nibble} {f : Feed} {m : Mask} {r : Active}

variable {t : Nat}

open Guardian (Faults)
open Rule30.Packet (Has)

/-- Read the four raw taps with the transposition for the current cursor. -/
def label (f : Feed) (k : Nat) (x : Row) : Nibble :=
  switch f k ⟨raw x%16,by omega⟩

def readQueue (f : Feed) (k : Nat) (x : Row) :=
  readWord (f (k/13)) (k%13) (label f k x)

theorem fields (g : Start x f m r) (a : Faults) (b : Mask) (k : Nat) :
    label f k (trial x a b (length*k+662))=here f (live m b) r k ∧
    (flag (trial x a b (length*k+662))=true ↔ queue f r k=[] ∧ live m b k=true) := by
  have w := active g a b k
  rw [code] at w
  have d := bridgeRead _ w
  rw [atTick _ _ _ _ (by decide),slice,if_neg (by omega),flight,if_pos (by decide)]
  constructor
  · have aux (z : Row) (v : Nibble) (p : raw z=(switch f k v).val) : label f k z=v := by
      have e : (⟨raw z%16,by omega⟩ : Nibble)=switch f k v := by
        apply Fin.ext
        change raw z%16=(switch f k v).val
        exact (congrArg (fun i => i%16) p).trans (Nat.mod_eq_of_lt (Fin.isLt _))
      rw [label,e,inverseSwitch]
    exact aux _ _ d.2.2
  rw [d.2.1,decide_eq_true_eq,←alarm]
  exact armed f (live m b) r k

theorem decoded (g : Start x f m r) (a : Faults) (b : Mask) (k : Nat) :
    readQueue f k (trial x a b (length*k+662))=queue f r k ∧
    (label f k (trial x a b (length*k+662))=14 ↔ (queue f r k).head?=some false) := by
  rw [readQueue,(fields g a b k).1]
  have h := displayState f (live m b) r k
  exact ⟨h.2.1,h.2.2.2.2.1⟩

theorem switchCycle (s : Script) (k : Nat) :
    switch (play s) (k+13*s.size)=switch (play s) k := by
  rw [switch,switch,commandCycle,show (k+13*s.size)%13=k%13 by omega]

theorem repeats (s : Script) : Echo.Repeats (stock (play s) (permit s)) (13*s.size) := by
  intro k
  change compile (command _ _ (13*s.size+k))=compile (command _ _ k)
  rw [Nat.add_comm _ k]
  apply congrArg Bridge.compile
  funext i
  rw [command,command,show k+13*s.size+1=k+1+13*s.size by omega,gateCycle,
    switchCycle,unpack,unpack,switchCycle,table,table,commandCycle,show (k+13*s.size)%13=k%13 by omega]

def selectInput (s : Script) (w : List Bool) :=
  code (play s) (permit s) (((List.finRange 14).find? fun i => tape i == w).getD 0) 0

theorem installed (s : Script) : ∃e : Encoding,∀r : Active,
    Start (e.row (tape r)) (play s) (permit s) r := by
  obtain ⟨e,g⟩ := (repeats s).encoding (by have := s.positive;omega) (selectInput s)
  refine ⟨e,fun r => ?_⟩
  have a := g (tape r)
  have h : ∀v : Active,((List.finRange 14).find? fun i => tape i == tape v).getD 0=v :=
    by decide +kernel
  rw [selectInput,h] at a
  exact a

end Repeater.Spare


end Rule30.TagRelay.Apex
