import Rule30.TagRelayApexSpool

/-! Two rows of literal measurements. Three bits give the length
at +702. Seven distinct sites on one row give the contents at +795,
padded by zeros. The head position is common to all four cursors. -/
namespace Rule30.TagRelay.Apex.Pin.Spool
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Rule30.Packet (Has evolve)
open Fir (view)
open Serial (Edits)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 60000000

def lengthBit (c : Cursor) (j : Fin 3) : Nat :=
  [[3227,3381,3225],[3018,3341,3302],[3022,3343,3381],[3014,3200,3083]][c.val]![j.val]!

def dataBit (c : Cursor) (j : Fin 7) : Nat := [
  [3100,2922,3163,2924,2735,2737,2741],[3100,2974,2948,2932,2735,2922,2737],
  [3100,3012,3088,3025,2983,3162,2735],[3100,2967,2948,2932,2983,2735,2737]
][c.val]![j.val]!

def lengthSite (c : Cursor) (j : Fin 3) : Int := -645+(-3064+↑(40:Nat)+↑(lengthBit c j))
def dataSite (c : Cursor) (j : Fin 7) : Int := -645+(-3064+↑(133:Nat)+↑(dataBit c j))

theorem distinct (c : Cursor) (j k : Fin 7) : dataSite c j=dataSite c k ↔ j=k :=
  by decide +revert +kernel

theorem head_site (c : Cursor) : dataSite c 0= -476 := by decide +revert +kernel

theorem size_value (c : Cursor) (i : Nibble) (h : used c i=true) :
    let bit := (evolve (packed i) 40).testBit
    (bit (lengthBit c 0)).toNat+2*(bit (lengthBit c 1)).toNat+
      4*(bit (lengthBit c 2)).toNat=(tape c i).length := by decide +revert +kernel

theorem data_value (c : Cursor) (i : Nibble) (h : used c i=true) (j : Fin 7) :
    (evolve (packed i) 133).testBit (dataBit c j)=(tape c i)[j.val]?.getD false :=
  by decide +revert +kernel

variable {x : Row} {i : Nibble} {e : Edits}

theorem pulse (g : Prepared x i) (e : Edits) (n : Nat) :
    Has (start (Serial.frame x e n)) (-3064) 3464 (packed (state i e n)) := by
  have v := routed (r:=Cross.reader) (n:=43662)
    (y:=Pin.west (table (cursor n)) (Stream.tape program (n+1))) (powered g e n) (by decide)
  have a : Has (start (Serial.frame x e n)) (-3064) 3064 preamble := by
    intro j l
    have h : plan.rail 43662-2≤ -3064 := by decide
    rw [v.2.1 _ (by omega) (by omega)]
    exact low ⟨j,l⟩
  refine a.append (m:=400) (b:=shot (state i e n)) ?_
  rw [←samePulse]
  intro k l
  simpa using (v.2.2 k l).symm

def size (c : Cursor) (y : Row) :=
  (y (lengthSite c 0)).toNat+2*(y (lengthSite c 1)).toNat+4*(y (lengthSite c 2)).toNat

theorem length (g : Prepared x i) (l : Legal e) (n : Nat) :
    size (cursor n) (Lamp.trace x e (541959*n+702))=(word i e n).length := by
  have d (j : Fin 3) : Lamp.trace x e (541959*n+702) (lengthSite (cursor n) j)=
      (evolve (packed (state i e n)) 40).testBit (lengthBit (cursor n) j) := by
    have a := ((pulse g e n).after (m:=3382) 40 (by decide)
      (lengthBit (cursor n) j) ((by decide +kernel :
        ∀c : Cursor,∀k : Fin 3,lengthBit c k<3382) _ _)).symm
    rw [start,Fir.view_run,view,←run_add] at a
    rw [Lamp.before _ _ _ _ (by decide)]
    exact a
  rw [size,d,d,d]
  exact size_value _ _ (valid g.2 l n)

theorem data (g : Prepared x i) (l : Legal e) (n : Nat) (j : Fin 7) :
    Lamp.trace x e (541959*n+795) (dataSite (cursor n) j)=(word i e n)[j.val]?.getD false := by
  have a := ((pulse g e n).after (m:=3198) 133 (by decide)
    (dataBit (cursor n) j) ((by decide +kernel :
      ∀c : Cursor,∀k : Fin 7,dataBit c k<3198) _ _)).symm
  rw [start,Fir.view_run,view,←run_add] at a
  rw [Lamp.before _ _ _ _ (by decide)]
  exact a.trans (data_value _ _ (valid g.2 l n) j)

theorem head (g : Prepared x i) (l : Legal e) (n : Nat) :
    Lamp.trace x e (541959*n+795) (-476)=
      (word i e n).head?.getD false := by
  have a := data g l n 0
  rw [head_site] at a
  rw [a,List.head?_eq_getElem?]
  rfl

theorem plain (g : Prepared x i) (n : Nat) (j : Fin 7) :
    size (cursor n) (run x (541959*n+702))=(Ivy.Fifo.line source (tape 0 i) n).length ∧
    run x (541959*n+795) (dataSite (cursor n) j)=
      (Ivy.Fifo.line source (tape 0 i) n)[j.val]?.getD false := by
  have h := And.intro (length g quiet n) (data g quiet n j)
  rwa [Lamp.raw,Lamp.raw,untouched g] at h

end Rule30.TagRelay.Apex.Pin.Spool
