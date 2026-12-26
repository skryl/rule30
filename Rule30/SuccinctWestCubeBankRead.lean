import Rule30.SuccinctWestCubeBankCode

/-! After the fourth input has been updated, its ray runs through
all 256 controlled changes. The receiver at site zero stays fixed.
These later reads move east at unit speed. -/
namespace Rule30.Succinct.West.Wave.Cube.Four.Bank
open Plan.Packed
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
set_option Elab.async false
set_option maxHeartbeats 3700000
attribute [local irreducible] Rule30.run

theorem atTime (a n t : Nat) (l : t<n) :
    (trace a n).testBit t=(evolve a t).testBit 0 := by
  induction t generalizing a n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      have g := join_left (L:=1) (i:=0) (j:=0) (n:=1) (x:=a)
        (y:=trace (Plan.Packed.update 1 a) n) (by decide) (by decide)
      exact g
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      have g := join_right (L:=1) (i:=t+1) (j:=0) (n:=1) (x:=a)
        (y:=trace (Plan.Packed.update 1 a) n) (by omega)
      simp only [bit,Nat.one_mul,Nat.add_zero,Nat.add_sub_cancel] at g
      rw [trace,g,ih _ n (by omega),show t+1=1+t by omega,Dock.evolve_add]
      rfl

variable {x : Row} {u v e q : Bool} {k : Nat} {o : Int}

theorem wide (h : Transport.View 23 25 x o (edge u v e q)) (i : Nat) (l : i<3160) :
    (source u v e q).testBit i=x (o+↑i) := by
  by_cases b : i<23
  · have t := join_left (L:=1) (j:=0) (x:=edge u v e q) (y:=Dock.sheet 6 >>> 25)
      (by decide) b
    simpa only [bit,Nat.one_mul,Nat.add_zero,source,h.1 i b] using t
  have t := join_right (L:=1) (j:=0) (x:=edge u v e q)
    (y:=Dock.sheet 6 >>> 25) (n:=23) (i:=i) (by omega)
  simp only [bit,Nat.one_mul,Nat.add_zero] at t
  rw [source,t,Nat.testBit_shiftRight,Dock.sheetBit _ _ (by omega),
    show o+↑i=o+↑(23:Nat)+↑(i-23:Nat) by omega,h.2]
  unfold Packet.supply Transport.supply pattern
  rw [show (3:Int)+↑(25+(i-23):Nat)=3+↑(25:Nat)+↑(i-23:Nat) by omega]

theorem slot (h : Transport.View 23 25 x o (edge u v e q)) (f : Fin 256) :
    run x (77+delay f) (o+↑(77+delay f:Nat))=(q ^^ (u && v && e) ^^ output f u v e) := by
  have b := (schedule f).1
  have a := (schedule f).2 u v e q
  rw [←verified,atTime _ _ _ (by omega),clock x o _ _ (wide h) _ 0 (by omega),
    Int.natCast_zero,Int.add_zero] at a
  exact a

theorem restored (h : Ready x (8*k) u v e q) (m : Nat) :
    Transport.View 23 25 (run x (137216*(k+m))) (-72+↑(137216*m:Nat)) (edge u v e q) := by
  have b := Roll.cruise (aboard h) (lanes u v e q).1 (k+m)
  rw [show left (8*k)-7+↑(137216*(k+m):Nat)= -72+↑(137216*m:Nat) by unfold left date;omega] at b
  constructor
  · intro i l
    exact (b.1 _ l).symm.trans ((lanes u v e q).2 ⟨i,l⟩)
  intro i
  change run x _ (-72+↑(137216*m:Nat)+23+↑i)=_
  rw [b.2]
  unfold Transport.supply pattern
  rw [show (3:Int)+↑(25:Nat)+↑i=28+↑(9*0+i:Nat) by omega]

def waitFor (m : Nat) (f : Fin 256) := 137216*m+delay f

theorem bank (h : Ready x (8*k) u v e q) (m : Nat) (f : Fin 256) :
    run x (date (8*k)+12+waitFor m f) (5+↑(waitFor m f))=
      (run x (date (8*k)+12) 5 ^^ output f u v e) := by
  rw [flip h,show date (8*k)+12+waitFor m f=137216*(k+m)+(77+delay f) by
    unfold waitFor;rw [timing];omega,run_add,
    show 5+↑(waitFor m f)= -72+↑(137216*m:Nat)+↑(77+delay f:Nat) by unfold waitFor;omega]
  exact slot (restored h m) f

end Rule30.Succinct.West.Wave.Cube.Four.Bank
