import Rule30.TagRelayApexSiren
import Rule30.TagRelayApexLossCheck

/-! On every visit, four adjacent cells give 0110 on label five and
0000 on each other label. This reading precedes the first sensor
difference by 49 ordinary ticks. -/
namespace Rule30.TagRelay.Apex.Siren
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Rule30.Packet (Has evolve)
open Rotor.Front.Pair.Compass (stock Lane)
open Ruler (frame)
open Fir (view)
set_option maxRecDepth 48000
set_option maxHeartbeats 180000000
set_option Elab.async false

variable {x y : Row} {i : Nibble} {k : Nat} {f : Finish}

private def six : Nat := 0xcde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c59743378

private theorem late :
    Sixteen.Ending.check 1432 six 1404 3464 (packed 6)
      18446744073709551615 path6=true := by decide +kernel

private theorem early (i : Nibble) (h : ¬(i=5 ∨ i=6)) :
    tick i≤1404 ∧ -1633+↑(1404-tick i:Nat)≤gap i-2+↑((1404-tick i)/10:Nat) := by
  decide +revert +kernel

theorem observed (h : Trigger x i) (j : Nat) (l : j<4) :
    frame x 1404 (-1636+↑j)=(if i=5 then 6 else 0 : Nat).testBit j := by
  by_cases b : i=5 ∨ i=6
  · rcases b with rfl|rfl
    · have e := Loss.packet_prefix h (1428+j) (by omega)
      rw [view] at e
      have d := (Loss.word ⟨j,l⟩).1
      dsimp only at d
      rw [e,show (-3064:Int)+(0+↑(1428+j))= -1636+↑j by omega] at d
      exact d
    · have a : Has (view x (-3064)) 0 3464 (packed 6) := by
        intro r u
        simpa [view] using h.has r u
      have e := ((Sixteen.Ending.begin a).advance late).1 (1428+j) (by omega)
      have d := (show ∀r : Fin 4,six.testBit (1428+r.val)=(0:Nat).testBit r.val by decide +kernel) ⟨j,l⟩
      dsimp only at d
      rw [e,frame,Fir.view_run,view,
        show (-3064:Int)+(0+↑(1428+j)+↑(1404:Nat))= -1636+↑j+↑(1404:Nat) by omega] at d
      exact d
  have a := early i b
  have g : Lane .right (frame x (tick i)) (90+tick i) (gap i-3) := h.entered.2
  have u := Ash.corridor g (r:=1404-tick i) (i:= -1636+↑j) (by omega)
  rw [←Ruler.add,show tick i+(1404-tick i)=1404 by omega,
    show 90+tick i+(1404-tick i)=1494 by omega] at u
  rw [u,if_neg (fun e => b (.inl e))]
  exact (show ∀a : Fin 4,stock 1494 (-1636+↑a.val)=(0:Nat).testBit a.val by decide +kernel) ⟨j,l⟩

theorem packet (g : Ready x (f.issue k y) i) :
    Has (run x 2066) (-877) 4 (if i=5 then 6 else 0) := by
  have a : Corridor (Apex.start x) (distance k) i :=
    routed (r:=reader) (y:=f.west (carry k y)) g (far k)
  let z : Row := fun j => if j<0 then west j else Apex.start x j
  have h : Trigger z i := by
    refine ⟨fun j q => if_pos q,?_⟩
    intro j q
    rw [←samePulse,←a.2.2 _ q]
    simp [z,show ¬(j:Int)<0 by omega]
  have e : ∀r,plan.rail (distance k)-2≤r → Apex.start x r=z r := by
    intro r l
    unfold z
    split
    · exact a.2.1 _ l ‹_›
    rfl
  intro j l
  have p := Ruler.same e 1404 (-1636+↑j)
    (by change -1636 + (j:Int) ≥ -1736-9*↑(distance k)-2;omega)
  have c := observed h j l
  rw [←p,frame,Apex.start,Fir.view_run,←run_add,view,
    show (-645:Int)+(-1636+↑j+↑(1404:Nat))= -877+↑j by omega] at c
  exact c.symm

theorem sent (g : Prepared x i) (n : Nat) :
    Has (run x (visit*n+2066)) (-877) 4 (if position i n=5 then 6 else 0) := by
  rw [run_add]
  exact packet (f:=step) (k:=spins) (launch (ready g n))

end Rule30.TagRelay.Apex.Siren
