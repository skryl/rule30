import Rule30.TagRelayApexBusy
import Rule30.TagRelayApexTagScreen

/-! Four contiguous data cells and a neighboring gate. Both phases
9 and 5 send the same 0110. The actual gate site differs between them. -/
namespace Rule30.TagRelay.Apex.Busy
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

def data (i : Nibble) : Nat := if i=closed ∨ i=5 then 6 else if i=ordinary then 1 else 0
def strip (i : Nibble) : Nat := 2*data i + (if i=5 then 0 else 1)

def raw5 : Nat := 0x152f61a7ec40bb61c9b03daed5d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2

private theorem check5 :
    Sixteen.Ending.check 1962 raw5 1021 3464 (packed 5)
      18446744073709551615 path5=true := by decide +kernel

theorem initial5 (h : Trigger x 5) :
    Has (view (frame x 1021) (-3064)) 0 1962 raw5 := by
  have a : Has (view x (-3064)) 0 3464 (packed 5) := by
    intro r u
    simpa [view] using h.has r u
  have e := ((Sixteen.Ending.begin a).advance check5).1
  have v : frame (view x (-3064)) 1021=view (frame x 1021) (-3064) :=
    funext fun j => Holly.Home.Nine.frameView x (-3064) j 1021
  rwa [v] at e

def raw9 : Nat := 0x70bfc596facf54d676b4cc085aed5d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2cba19bc297ad2a3ab9a9c6cf165d0cde14bd6951d5cd4e3678b2e866f0a5eb4a8eae6a71b3c5974337852f5a547573538d9e2

private theorem check9 :
    Sixteen.Ending.check 1980 raw9 1021 3464 (packed 9)
      18446744073709551615 path9=true := by decide +kernel

theorem initial9 (h : Trigger x 9) :
    Has (view (frame x 1021) (-3064)) 0 1980 raw9 := by
  have a : Has (view x (-3064)) 0 3464 (packed 9) := by
    intro r u
    simpa [view] using h.has r u
  have e := ((Sixteen.Ending.begin a).advance check9).1
  have v : frame (view x (-3064)) 1021=view (frame x 1021) (-3064) :=
    funext fun j => Holly.Home.Nine.frameView x (-3064) j 1021
  rwa [v] at e


private theorem early (i : Nibble) (m : i∈labels) (h : ¬(i=5 ∨ i=9 ∨ i=2)) :
    tick i≤1021 ∧ -1157+↑(1021-tick i:Nat)≤gap i-2+↑((1021-tick i)/10:Nat) ∧ strip i=1 := by
  decide +revert +kernel

theorem observed (h : Trigger x i) (m : i∈labels) (j : Nat) (l : j<5) :
    frame x 1021 (-1161+↑j)=(strip i).testBit j := by
  by_cases b : i=5 ∨ i=9 ∨ i=2
  · rcases b with rfl|rfl|rfl
    · have e := initial5 h (1903+j) (by omega)
      rw [view] at e
      have d := (show ∀r : Fin 5,raw5.testBit (1903+r.val)=(strip 5).testBit r.val
        by decide +kernel) ⟨j,l⟩
      dsimp only at d
      rw [e,show (-3064:Int)+(0+↑(1903+j))= -1161+↑j by omega] at d
      exact d
    · have e := initial9 h (1903+j) (by omega)
      rw [view] at e
      have d := (show ∀r : Fin 5,raw9.testBit (1903+r.val)=(strip 9).testBit r.val
        by decide +kernel) ⟨j,l⟩
      dsimp only at d
      rw [e,show (-3064:Int)+(0+↑(1903+j))= -1161+↑j by omega] at d
      exact d
    · have d : Tag.Screen.Verified 2 1021 1908 := by
        refine .inl ⟨"3333333333333333333333333333333333333333333333333333333333333333333333333333113333333333333333333333133333333133333333333333333333313333333333313333333333333333333333331333333331133331333333333333333333333333333333333333333333333113333333333333333333333333333333333333333331333333333333333333333333333333333333333333333333333333333333333333333333333",?_⟩
        decide +kernel
      have e := d.sound h.has (1903+j) (by omega)
      have r := (show ∀r : Fin 5,(evolve (packed 2) 1021).testBit (1903+r.val)=
        (strip 2).testBit r.val by decide +kernel) ⟨j,l⟩
      dsimp only at r
      rw [e,show (-3064:Int)+↑(1021:Nat)+↑(1903+j)= -1161+↑j+↑(1021:Nat) by omega] at r
      exact r
  have a := early i m b
  have g : Lane .right (frame x (tick i)) (90+tick i) (gap i-3) := h.entered.2
  have u := Ash.corridor g (r:=1021-tick i) (i:= -1161+↑j) (by omega)
  rw [←Ruler.add,show tick i+(1021-tick i)=1021 by omega,
    show 90+tick i+(1021-tick i)=1111 by omega] at u
  rw [u,a.2.2]
  exact (show ∀a : Fin 5,stock 1111 (-1161+↑a.val)=(1:Nat).testBit a.val by decide +kernel) ⟨j,l⟩

theorem conduit (g : Ready x (f.issue k y) i) :
    ∃z,Trigger z i ∧ ∀j : Nat,run x 1683 (-2688+↑j)=frame z 1021 (-3064+↑j) := by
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
  refine ⟨z,h,fun j => ?_⟩
  have p := Ruler.same e 1021 (-3064+↑j)
    (by change -3064 + (j:Int) ≥ -1736-9*↑(distance k)-2
        have b := far k
        omega)
  rw [frame,Apex.start,Fir.view_run,←run_add,view,
    show (-645:Int)+(-3064+↑j+↑(1021:Nat))= -2688+↑j by omega] at p
  exact p

theorem packet (g : Ready x (f.issue k y) i) (m : i∈labels) :
    Has (run x 1683) (-785) 5 (strip i) := by
  obtain ⟨z,h,e⟩ := conduit g
  intro j l
  have p := e (1903+j)
  rw [show (-2688:Int)+↑(1903+j)= -785+↑j by omega,
      show (-3064:Int)+↑(1903+j)= -1161+↑j by omega] at p
  exact ((observed h m j l).symm.trans p.symm)

theorem sent (g : Prepared x i) (m : i∈labels) (n : Nat) :
    Has (run x (visit*n+1683)) (-784) 4 (data (position i n)) ∧
    run x (visit*n+1683) (-785)=decide (position i n≠5) := by
  rw [run_add]
  have a := packet (f:=step) (k:=spins) (launch (ready g n)) (stays i m n)
  constructor
  · intro j l
    have q := (show ∀v : Nibble,∀r : Fin 4,(data v).testBit r.val=(strip v).testBit (1+r.val)
      by decide +kernel) (position i n) ⟨j,l⟩
    dsimp only at q
    rw [q,a (1+j) (by omega),show (-785:Int)+↑(1+j)= -784+↑j by omega]
  · have q := (show ∀v : Nibble,(strip v).testBit 0=decide (v≠5)
      by decide +kernel) (position i n)
    exact (a 0 (by decide)).symm.trans q

end Rule30.TagRelay.Apex.Busy
