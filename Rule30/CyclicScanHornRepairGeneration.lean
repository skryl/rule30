import Rule30.CyclicScanHornRepairEffect

/-! A generated 0110 becomes a generated 0010 by changing only site +5. Its two data bits become two different new output decisions nine and ten pops later. Further cycles double the surviving train. -/
namespace Rule30.CyclicScan.HornRepair
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine hiding yes blank
open Rotor.Front.Pair.Compass.Siren (flag Burst)
open Key Mode Edit Test
set_option Elab.async false

open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Siren (render train more)

def four (x : Row) (p : Nat) (s : Test) (j : Nat) : Word :=
  [picture x p s (readTime (4*j)) 5,picture x p s (readTime (4*j+1)) 5,
    picture x p s (readTime (4*j+2)) 5,picture x p s (readTime (4*j+3)) 5]

def Again (x : Row) (p : Nat) (s : Test) (j : Nat) :=
  four x p s j=flag ∧ Printed x p s (4*j+1) ∧ Printed x p s (4*j+2)

theorem pair (p n : Nat) :
    key p (4*tailAt p n+1)=fire ∧ key p (4*tailAt p n+2)=fire := by
  simp (disch := omega) only [key,tailAt,firstPop,date,if_pos,if_neg,and_true]

variable {x : Row} {p : Nat} {s : Test}

theorem readFour (g : Ready x p (sourceBit s)) (j : Nat) :
    four x p s j=(block p s j).1 := by
  rw [four,(here g _).reads,(here g _).reads,(here g _).reads,(here g _).reads]
  rfl

theorem reissued (g : Ready x p true) (n : Nat) :
    Again x p (clean true) (tailAt p n) := by
  rw [Again,readFour (s:=clean true) g,
    twins _ _ _ (by unfold tailAt;omega) rfl (by intro h;contradiction) (by intro r h;contradiction),
    printed (s:=clean true) g,printed (s:=clean true) g,cleanFlag,cleanFlag]
  exact ⟨rfl,pair p n⟩

theorem rejoined (g : Ready x p true) (e : Edit) (n : Nat)
    (l : atPop p e<4*tailAt p n) (h : 0<n) :
    queue p (patch e) (4*tailAt p n)=render (train n) ∧ Again x p (patch e) (tailAt p n) := by
  have u : firstPop p+9<4*tailAt p n := by unfold firstPop tailAt;omega
  have a : ∀r,patch e=patch (skipTwin r) → date p+2+r≠tailAt p n := by
    intro r b
    rw [Test.patch.inj b,atPop,firstPop] at l
    omega
  refine ⟨survives p e n l h,?_⟩
  rw [Again,readFour (s:=patch e) g,twins _ _ _ (by unfold tailAt;omega) rfl
      (by unfold tailAt;omega) a,
    printed (s:=patch e) g,printed (s:=patch e) g,exactLoss,exactLoss]
  exact ⟨rfl,⟨(pair p n).1,by unfold lost;omega⟩,(pair p n).2,by unfold lost;omega⟩

theorem unbounded (g : Ready x p true) (e : Edit) (n : Nat) (l : atPop p e<4*tailAt p n)
    (h : 0<n) :
    let j := tailAt p n
    queue p (patch e) (4*j)=render (train n) ∧ Again x p (patch e) j ∧
    queue p (patch e) (4*(j+n))=render (train (2*n)) ∧ Again x p (patch e) (j+n) ∧
    Again x p (patch e) (j+n+1) := by
  have a := rejoined g e n l h
  have b := rejoined g e (2*n) (by unfold tailAt at *;omega) (by omega)
  have c := rejoined g e (2*n+1) (by unfold tailAt at *;omega) (by omega)
  rw [show tailAt p (2*n)=tailAt p n+n by unfold tailAt;omega] at b
  rw [show tailAt p (2*n+1)=tailAt p n+n+1 by unfold tailAt;omega] at c
  exact ⟨a.1,a.2,b.1,b.2,c.2⟩

theorem oneSite (g : Ready x p true) :
    let a := firstPop p
    let z := picture x p (patch nick)
    let u := writeTime a
    Printed x p (clean true) a ∧
    (∀j,j≠5 → z u j=run x u j) ∧ run x u 5=true ∧ z u 5=false ∧
    z u 3=false ∧ pins (z u)=chip ∧ payload (z u)=chip ∧
    four x p (patch nick) (date p+2)=payload (z u) ∧
    run x (readTime (a+9)) 5=true ∧ z (readTime (a+9)) 5=false ∧
    Printed x p (clean true) (a+9) ∧ Display (z (writeTime (a+9))) [] ∧
    Printed x p (patch nick) (a+10) ∧ Again x p (patch nick) (date p+3) := by
  dsimp only
  have a := diagnostic g nick
  dsimp only [atPop] at a
  have v := a.2.2.2.1
  have w := a.2.2.2.2
  have f : pins (run x (writeTime (firstPop p)))=flag := a.1.2.2.1.mpr rfl
  unfold pins flag at f
  simp only [List.cons.injEq,and_true] at f
  obtain ⟨t0,t1,t2,t3⟩ := f
  have c := (recovers p).1
  have d := (here (s:=clean true) g (firstPop p+9)).reads
  have m := (here (s:=patch nick) g (firstPop p+9)).reads
  rw [head,c] at d
  rw [head,c,mode,if_pos (by omega)] at m
  have r := (here (s:=patch nick) g (firstPop p+9)).writes
  rw [eliminates,atPop,if_neg (by omega),if_pos ⟨rfl,rfl⟩] at r
  refine ⟨(printed (s:=clean true) g _).mpr ((cleanFlag _ _).mpr (cuts p nick).1),?_,
    a.2.1,?_,w.2.1,?_,w.1,?_,d,m,(printed (s:=clean true) g _).mpr ((cleanFlag _ _).mpr c),
    r,(printed (s:=patch nick) g _).mpr ((exactLoss _ _ _).mpr
      ⟨(recovers p).2,by unfold lost;rw [atPop];omega⟩),
    (rejoined g nick 1 (by unfold tailAt;rw [atPop,firstPop];omega) (by decide)).2⟩
  · intro j z
    rw [v,switch,listed,decide_eq_false z,Bool.false_xor]
  · rw [v,switch,a.2.1]
    rfl
  · rw [v,pins,switch,switch,switch,switch,t0,t1,t2,t3]
    rfl
  rw [readFour (s:=patch nick) g,nicked,w.1]
  rfl

end Rule30.CyclicScan.HornRepair
