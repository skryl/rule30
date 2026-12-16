import Rule30.TagRelayApexLossReceiver

/-! Clear both ones of the literal flag. Fourteen ordinary steps later,
the disturbed wave has entered the canonical phase-six lane. -/
namespace Rule30.TagRelay.Apex.Loss.Blank
open HiddenTile
open Rule30.Packet (Has evolve)
open Rotor.Front.Pair.Compass (stock Lane)
open Fir (view)
open Ruler (frame)
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def cut (x : Row) : Row := fun j =>
  if j= -1634 then false else Loss.cut x j

def blanked := damaged ^^^ (1 <<< 1430)

variable {x y : Row} {j : Int} {t n : Nat}

theorem strip (h : Trigger x 5) : Has (cut x) (-3064) 1469 blanked := by
  have u : Has (Loss.cut x) (-3064) 1469 damaged := by
    intro k l
    simpa only [view,Int.zero_add] using Loss.strip h k l
  have q : Loss.cut x (-1634)=true :=
    (u 1430 (by decide)).symm.trans (by decide +kernel : damaged.testBit 1430=true)
  have e : Recurrent.toggle (Loss.cut x) (-3064+↑(1430:Nat))=cut x := by
    funext r
    rw [Recurrent.toggle,cut,show (-3064:Int)+↑(1430:Nat)= -1634 by decide]
    split
    · subst r;rw [q];rfl
    rfl
  have a := Recurrent.changed u 1430
  rwa [e] at a

theorem restored (h : Trigger x 5) :
    Has (run (cut x) 14) (-3064+↑(14:Nat)) (width 6) (target 6) :=
  ((strip h).after (m:=1441) 14 (by decide)).replace (by decide) (by decide +kernel)

private theorem early (x : Row) (h : j+2*↑t< -1635) :
    frame (cut x) t j=frame x (1404+t) j := by
  rw [Ruler.add,frame,frame]
  apply light_cone
  intro k _ u
  rw [cut,if_neg (by omega),Loss.cut,if_neg (by omega)]

theorem matched (h : Trigger x 5) (p : Trigger y 6) (l : j≤ -1641) :
    frame (cut x) 14 j=frame y 1418 j := by
  by_cases a : j< -3064
  · rw [early x (by omega),frame,frame]
    apply light_cone
    intro k _ u
    rw [h.1 _ (by omega),p.1 _ (by omega)]
  let r := (j+3064).toNat
  have u : r<width 6 := by change r<1424;unfold r;omega
  have z := (restored h r u).symm.trans (p.prefix r u)
  rw [show tick 6=1418 by rfl,
    show (-3064:Int)+↑(14:Nat)+↑r=j+↑(14:Nat) by unfold r;omega,
    show (-3064:Int)+↑(1418:Nat)+↑r=j+↑(1418:Nat) by unfold r;omega] at z
  exact z

theorem lane (h : Trigger x 5) : Lane .right (frame (cut x) 14) 1508 (-1645) := by
  let y : Row := fun j => if j<0 then west j else (shot 6).testBit j.toNat
  have p : Trigger y 6 := by
    refine ⟨fun _ q => if_pos q,?_⟩
    intro k _
    simp [y,show ¬(k:Int)<0 by omega]
  have z : Lane .right (frame y 1418) 1508 (-1645) := p.entered.2
  refine ⟨z.1,⟨?_,0,by decide,fun _ l => False.elim (Nat.not_lt_zero _ l)⟩,?_⟩
  · intro k l
    change k<5 at l
    rw [matched h p (by omega)]
    exact z.2.1.1 k l
  intro k l
  rw [matched h p (by omega)]
  exact z.2.2 k l

private theorem extend (g : Corridor x n 5) :
    ∃y,Trigger y 5 ∧ ∀j,plan.rail n-2≤j → x j=y j := by
  let y : Row := fun j => if j<0 then west j else x j
  refine ⟨y,⟨fun j q => if_pos q,?_⟩,?_⟩
  · intro k l
    rw [←samePulse,←g.2.2 _ l]
    simp [y,show ¬(k:Int)<0 by omega]
  intro j l
  unfold y
  split
  · exact g.2.1 _ l ‹_›
  rfl

private theorem common (e : ∀j,plan.rail n-2≤j → x j=y j) (a : plan.rail n-2≤j) :
    frame (cut x) t j=frame (cut y) t j := by
  refine Ruler.same (a:=plan.rail n-2) ?_ _ _ a
  intro k l
  rw [cut,cut,Loss.cut,Loss.cut,Ruler.same e _ _ l]

theorem column (g : Corridor x n 5) (a : plan.rail n-2≤ -1643-↑t) :
    frame (cut x) t (-1643-↑t)=stock (1494+t) (-1643-↑t) := by
  obtain ⟨y,h,e⟩ := extend g
  rw [common e a]
  by_cases l : t<14
  · have b : ∀s : Fin 14,(evolve blanked s.val).testBit (1421-s.val)=
        stock (1494+s.val) (-1643-↑s.val) := by decide +kernel
    have z := b ⟨t,l⟩
    dsimp only at z
    rw [(strip h).after (m:=1422) t (by omega) _ (by omega),
      show (-3064:Int)+↑t+↑(1421-t:Nat)= -1643-↑t+↑t by omega] at z
    exact z
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [Ruler.add,←Nat.add_assoc]
  exact Ash.corridor (lane h) (by omega)

theorem early_wire (g : Corridor x n 5) (l : t<flight n+18)
    (a : plan.rail n-2≤j) (b : j<plan.rail n+4) :
    frame (cut x) t j=stock (1494+t) j := by
  obtain ⟨y,h,e⟩ := extend g
  rw [common e a]
  have v : plan.rail n= -1736-9*↑n := rfl
  by_cases u : t<14
  · have m := g.1
    rw [early y (by omega),show 1494+t=90+(1404+t) by omega,
      ←Rotor.Front.Pair.Compass.DoubleTape.phase,frame,frame]
    apply light_cone
    intro k _ q
    rw [h.1 _ (by omega),west,if_pos (by omega)]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt u)
  rw [Ruler.add,←Nat.add_assoc]
  unfold flight at l
  exact Ivy.secure (lane h) (n+10) s (by omega) j (by omega)

theorem lower (g : Corridor x n 5) (u : t≤flight n) (b : j<plan.rail n) :
    frame (cut x) t j=frame x (1404+t) j := by
  induction t generalizing j with
  | zero =>
    have v : plan.rail n= -1736-9*↑n := rfl
    exact early x (by omega)
  | succ t ih =>
    by_cases a : j<plan.rail n-2
    · rw [advance,Nat.add_succ,advance,ih (by omega) (by omega),ih (by omega) (by omega),
        ih (by omega) (by omega)]
    have w : plan.date n=1500+10*n := rfl
    unfold flight at u
    rw [early_wire g (by unfold flight;omega) (by omega) (by omega),
      g.sent.fence (by omega) (by omega) b,←Nat.add_assoc plan.phase];rfl

theorem last_wire (g : Corridor x n 5) (a : plan.rail n-2≤j) (b : j≤plan.rail n+5) :
    frame (cut x) (flight n+18) j=
      if j=plan.rail n+4 then false else stock (1494+(flight n+18)) j := by
  obtain ⟨y,h,e⟩ := extend g
  have v : plan.rail n= -1736-9*↑n := rfl
  rw [common e a,show flight n+18=14+10*(n+10) by unfold flight;omega,
    Ruler.add,Ivy.reached ((lane h).right (n+10)).1 j (by omega),
    show -1645-9*↑(n+10:Nat)+3=plan.rail n+4 by omega,←Nat.add_assoc]

end Rule30.TagRelay.Apex.Loss.Blank
