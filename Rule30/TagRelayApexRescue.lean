import Rule30.TagRelayApexGuardianFlight

/-! A second stationary site, thirteen cells east of the original
column. Nine steps after the clears it distinguishes a fully erased
flag from every ordinary command, including ordinary phase six. -/
namespace Rule30.TagRelay.Apex.Rescue
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Rule30.Packet (Has evolve)
open Rotor.Front.Pair.Compass (stock Lane)
open Ruler (frame)
open Fir (view)
open Guardian (Mode)
set_option maxRecDepth 48000
set_option maxHeartbeats 160000000
set_option Elab.async false

variable {x y : Row} {i : Nibble} {n : Nat} {r : Receiver}

private theorem late :
    Sixteen.Ending.check 1426 (evolve (packed 6) 1413) 1413 3464 (packed 6)
      18446744073709551615 path6=true := by decide +kernel

private theorem early (i : Nibble) (h : ¬(i=5 ∨ i=6)) :
    tick i≤1413 ∧ -1639+↑(1413-tick i:Nat)≤gap i-2+↑((1413-tick i)/10:Nat) := by
  decide +revert +kernel

theorem ordinary (h : Trigger x i) (u : i≠5) :
    frame x 1413 (-1639)=true := by
  by_cases p : i=6
  · subst i
    have a : Has (view x (-3064)) 0 3464 (packed 6) := by
      intro j q
      simpa [view] using h.has j q
    have e := ((Sixteen.Ending.begin a).advance late).1 1425 (by decide)
    rw [frame,Fir.view_run,view,
      show (-3064:Int)+(0+↑(1425:Nat)+↑(1413:Nat))= -1639+↑(1413:Nat) by omega] at e
    exact e.symm.trans (by decide +kernel : (evolve (packed 6) 1413).testBit 1425=true)
  have a := early i (by simp [u,p])
  have g : Lane .right (frame x (tick i)) (90+tick i) (gap i-3) := h.entered.2
  have z := Ash.corridor g (r:=1413-tick i) (i:= -1639) (by omega)
  rw [←Ruler.add,show tick i+(1413-tick i)=1413 by omega,
    show 90+tick i+(1413-tick i)=1503 by omega] at z
  rw [z]
  decide +kernel

private def edited (a : Mode) (x : Row) :=
  match a with
  | .pass => frame x 1404
  | .nick => Loss.cut x
  | .blank => Loss.Blank.cut x

private theorem leaf (h : Trigger x 5) (a : Mode) :
    frame (edited a x) 9 (-1639)=decide (a=.nick) := by
  have p (z : Row) (w : Nat) (v : Has (view z (-3064)) 0 1469 w) :
      frame z 9 (-1639)=(evolve w 9).testBit 1425 := by
    have b := v.after (m:=1426) 9 (by decide) 1425 (by decide)
    rw [Fir.view_run,view,
      show (-3064:Int)+(0+↑(9:Nat)+↑(1425:Nat))= -1639+↑(9:Nat) by omega] at b
    exact b.symm
  cases a
  · rw [edited,p _ _ (Loss.packet_prefix h)]
    decide +kernel
  · rw [edited,p _ _ (Loss.strip h)]
    decide +kernel
  have u : Has (view (Loss.Blank.cut x) (-3064)) 0 1469 Loss.Blank.blanked := by
    intro j l
    simpa only [view,Int.zero_add] using Loss.Blank.strip h j l
  rw [edited,p _ _ u]
  decide +kernel

private theorem adjust (x : Row) (a : Mode) :
    edited a (start x)=view (Guardian.clear a (run x 2066)) 759 := by
  cases a
  · rw [edited,Guardian.pass]
    funext j
    rw [frame,start,Fir.view_run,←run_add,view,view,
      show (-645:Int)+(j+↑(1404:Nat))=759+j by omega]
  · rw [edited,Guardian.nick,Loss.coordinates]
  rw [edited,Guardian.blank,Loss.Blank.coordinates]

theorem wire (g : Ready x (route r n y) i) (l : 148≤n) (a : Mode) :
    run (Guardian.clear a (run x 2066)) 9 (-871)=false ↔ i=5 ∧ a≠.nick := by
  have b := routed g l
  let z : Row := fun j => if j<0 then west j else start x j
  have h : Trigger z i := by
    refine ⟨fun j q => if_pos q,?_⟩
    intro j q
    rw [←samePulse,←b.2.2 _ q]
    simp [z,show ¬(j:Int)<0 by omega]
  have e : ∀j,plan.rail n-2≤j → start x j=z j := by
    intro j q
    unfold z
    split
    · exact b.2.1 _ q ‹_›
    rfl
  have m : plan.rail n-2≤ -1639 := by change -1736-9*(n:Int)-2≤_;omega
  by_cases u : i=5
  · subst i
    have d : ∀j,plan.rail n-2≤j → edited a (start x) j=edited a z j := by
      intro j q
      cases a <;> simp only [edited,Loss.Blank.cut,Loss.cut,Ruler.same e _ _ q]
    have w := (Ruler.same d 9 (-1639) m).trans (leaf h a)
    rw [adjust,frame,Fir.view_run,view,
      show (759:Int)+(-1639+↑(9:Nat))= -871 by decide] at w
    simp [w]
  have d : Guardian.clear a (run x 2066)=run x 2066 := by
    cases a
    · exact Guardian.pass _
    · rw [Guardian.nick,Loss.unchanged g l u]
    rw [Guardian.blank,Loss.Blank.unchanged g l u]
  have w := (Ruler.same e 1413 (-1639) m).trans (ordinary h u)
  rw [frame,start,Fir.view_run,←run_add,view,
    show (-645:Int)+(-1639+↑(1413:Nat))= -871 by decide] at w
  rw [d,←run_add,show 2066+9=662+1413 by decide,w]
  simp [u]

end Rule30.TagRelay.Apex.Rescue
