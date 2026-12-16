import Rule30.TagRelayApexSoloTicks

/-! Two consecutive samples classify the four physical outcomes.
After the transient the column follows the same period-101 stock in
all cases, providing the guard for an unclocked detector. -/
namespace Rule30.TagRelay.Apex.Solo
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Rule30.Packet (Has evolve)
open Rotor.Front.Pair.Compass (stock Lane bit)
open Ruler (frame)
open Fir (view)
open Guardian (Mode)
set_option maxRecDepth 48000
set_option maxHeartbeats 90000000
set_option Elab.async false

variable {x y : Row} {i : Nibble} {n t : Nat} {r : Receiver}

private theorem normal (h : Trigger x i) (l : i≠5) : run x 1414 (-226)=false := by
  by_cases u : i=6
  · subst i
    exact air h _ path6 (by decide) (by decide +kernel) (by decide +kernel)
  have d : tick i≤1414 ∧ -226-↑(tick i)≤gap i-2+↑((1414-tick i)/10:Nat) := by
    exact (show ∀j : Nibble,j≠5 → j≠6 →
      tick j≤1414 ∧ -226-↑(tick j)≤gap j-2+↑((1414-tick j)/10:Nat)
      by decide +kernel) i l u
  rw [through h _ (by decide) d.1 d.2]
  decide +kernel

private def edit (a : Mode) (x : Row) :=
  match a with
  | .pass => frame x 1404
  | .nick => Loss.cut x
  | .blank => Loss.Blank.cut x

private theorem agreement (e : ∀j,plan.rail n-2≤j → x j=y j) (a : Mode) (t : Nat)
    (u : plan.rail n-2≤ -1630-↑t) :
    frame (edit a x) t (-1630-↑t)=frame (edit a y) t (-1630-↑t) := by
  apply Ruler.same (a:=plan.rail n-2) _ _ _ u
  intro j q
  cases a <;> simp only [edit,Loss.Blank.cut,Loss.cut,Ruler.same e _ _ q]

private theorem adjusted (x : Row) (a : Mode) (t : Nat) :
    run (Guardian.clear a (run x 2066)) t site=
      frame (edit a (start x)) t (-1630-↑t) := by
  have p : edit a (start x)=view (Guardian.clear a (run x 2066)) 759 := by
    cases a
    · rw [edit,Guardian.pass]
      funext j
      rw [frame,start,Fir.view_run,←run_add,view,view,
        show (-645:Int)+(j+↑(1404:Nat))=759+j by omega]
    · rw [edit,Guardian.nick,Loss.coordinates]
    rw [edit,Guardian.blank,Loss.Blank.coordinates]
  rw [p,frame,Int.sub_add_cancel,Fir.view_run,view]
  rfl

private theorem next_bit (h : Trigger x 5) (a : Mode) :
    frame (edit a x) 10 (-1640)=decide (a≠.blank) := by
  have p (z : Row) (w : Nat) (v : Has (view z (-3064)) 0 1469 w) :
      frame z 10 (-1640)=(evolve w 10).testBit 1424 := by
    have b := v.after (m:=1425) 10 (by decide) 1424 (by decide)
    rw [Fir.view_run,view,
      show (-3064:Int)+(0+↑(10:Nat)+↑(1424:Nat))= -1640+↑(10:Nat) by omega] at b
    exact b.symm
  cases a
  · rw [edit,p _ _ (Loss.packet_prefix h)]
    decide +kernel
  · rw [edit,p _ _ (Loss.strip h)]
    decide +kernel
  have u : Has (view (Loss.Blank.cut x) (-3064)) 0 1469 Loss.Blank.blanked := by
    intro j l
    simpa only [view,Int.zero_add] using Loss.Blank.strip h j l
  rw [edit,p _ _ u]
  decide +kernel

private theorem ineffective (g : Ready x (route r n y) i) (l : 148≤n) (a : Mode) (u : i≠5) :
    Guardian.clear a (run x 2066)=run x 2066 := by
  cases a
  · exact Guardian.pass _
  · rw [Guardian.nick,Loss.unchanged g l u]
  rw [Guardian.blank,Loss.Blank.unchanged g l u]

theorem wire (g : Ready x (route r n y) i) (l : 148≤n) (a : Mode) :
    run (Guardian.clear a (run x 2066)) 10 site=true ↔ i=5 ∧ a≠.blank := by
  by_cases u : i=5
  · subst i
    obtain ⟨z,h,e⟩ := extend (routed g l)
    rw [adjusted,agreement e a _ (by change -1736-9*(n:Int)-2≤_;omega),
      show (-1630:Int)-↑(10:Nat)= -1640 by decide,next_bit h a]
    simp
  rw [ineffective g l a u,←run_add,
    show 2066+10=662+1414 by decide,seen g l _ (by decide) false (fun _ h => normal h u)]
  simp [u]

private theorem far (h : Trigger x i) (l : 1620≤t) :
    frame x t (-226-↑t)=stock (90+t) (-226-↑t) := by
  have b : tick i≤1620 ∧ -226-↑(tick i)≤gap i-2+↑((1620-tick i)/10:Nat) := by
    exact (show ∀j : Nibble,
      tick j≤1620 ∧ -226-↑(tick j)≤gap j-2+↑((1620-tick j)/10:Nat)
      by decide +kernel) i
  have a : Lane .right (frame x (tick i)) (90+tick i) (gap i-3) := h.entered.2
  have z := Ash.corridor a (r:=t-tick i) (i:= -226-↑t) (by omega)
  rwa [←Ruler.add,show tick i+(t-tick i)=t by omega,
    show 90+tick i+(t-tick i)=90+t by omega] at z

private theorem edited_far (h : Trigger x 5) (a : Mode) (l : 216≤t) :
    frame (edit a x) t (-1630-↑t)=stock (1494+t) (-1630-↑t) := by
  cases a
  · rw [edit,←Ruler.add,show (-1630:Int)-↑t= -226-↑(1404+t:Nat) by omega,far h (by omega),
      ←Nat.add_assoc 90]
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 96≤t by omega)
    rw [edit,Ruler.add,←Nat.add_assoc]
    exact Ash.corridor (Loss.lane h) (by omega)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 14≤t by omega)
  rw [edit,Ruler.add,←Nat.add_assoc]
  exact Ash.corridor (Loss.Blank.lane h) (by omega)

theorem stock_after (g : Ready x (route r n y) i) (l : 148≤n) (a : Mode)
    (m : 2282≤t) (u : t≤2161+9*n) :
    run (Guardian.clear a (run x 2066)) (t-2066) site=background t := by
  obtain ⟨z,h,e⟩ := extend (routed g l)
  by_cases p : i=5
  · subst i
    rw [adjusted,agreement e _ _ (by change -1736-9*(n:Int)-2≤_;omega),
      edited_far h a (by omega),background,stock]
    exact bit.same (by omega)
  rw [ineffective g l a p,←run_add,show 2066+(t-2066)=662+(t-662) by omega]
  have b := Ruler.same e (t-662) (-226-↑(t-662:Nat))
    (by change -1736-9*(n:Int)-2≤_;omega)
  rw [far h (by omega),frame,Int.sub_add_cancel,start,Fir.view_run,←run_add,view] at b
  rw [show site= -645+ -226 by decide,b,stock,background]
  exact bit.same (by omega)

end Rule30.TagRelay.Apex.Solo
