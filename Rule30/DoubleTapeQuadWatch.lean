import Rule30.DoubleTapeQuadStream

/-!
The four-state interface has a common delimiter 572 ticks into
any table operation. The stock part pins the phase. For aligned
delimiters the eastbound marker itself supplies a discrepancy.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Watch
open Ruler
set_option Elab.async false

structure Burst (x : Row) (q : State) : Prop where
  west : ∀ i < (-71:Int), x i=stock 0 i
  flag : x (-68)=true
  lane : Lane .right (frame x (wait q)) (wait q) (-810+(place q:Int))

variable {x y : Row} {q : State} {t : Nat} {j : Int}

theorem burst (h : Impact 195 x y q) : Burst (shield 195 x) q := by
  refine ⟨h.low,?_,h.lane⟩
  have ok (s : State) : 3<length s ∧ (expanded s).testBit 3=true :=
    by decide +revert +kernel
  rw [shield,if_neg (by unfold cells;omega)]
  exact (h.2 3 (ok q).1).trans (ok q).2

theorem clipped {a : Nat} (h : Burst x q) (l : wait q≤t) (u : t<wait q+10*a)
    (b : j-↑t < -810+(place q:Int)-9*a+2) :
    run x t j=stock t (j-↑t) := by
  have e := (h.lane.right a).2 (t-wait q) (by omega) _ b
  rwa [←Ruler.add,show wait q+(t-wait q)=t by omega,frame,Int.sub_add_cancel] at e

theorem Burst.lower (h : Burst x q) (t : Nat) (hi : j≤ -800) :
    run x t j=stock t (j-↑t) := by
  have b (s : State) : wait s≤88 ∧ 645≤place s := by decide +revert +kernel
  obtain ⟨l,m⟩ := b q
  by_cases a : wait q≤t
  · exact clipped (a:=t/10+1) h a (by omega) (by omega)
  have z : run x t j=run (stock 0) t j := light_cone (fun _ _ _ => h.west _ (by omega))
  rw [z,←Nat.zero_add t]
  have u := phase 0 t
  rw [Nat.zero_add] at u ⊢
  rw [←u,frame,Int.sub_add_cancel]

private theorem contact3 (l : Lane .right x 98 (-174)) :
    frame x 3 (-175)=false := by
  have f : Rule30.Packet.Has x (-175) 6 35 := by
    intro i hi
    by_cases p : i<1
    · rw [l.early _ (by omega)]
      exact (show ∀ k : Fin 1, (35:Nat).testBit k.val=stock 98 (-175+k.val) by
        decide +kernel) ⟨i,p⟩
    rw [show (-175:Int)+i= -174+↑(i-1:Nat) by omega,l.2.1.1 _ (by change _<5;omega)]
    exact (show ∀ k : Fin 6, 1≤k.val →
      (35:Nat).testBit k.val=(17:Nat).testBit (k.val-1) by decide +kernel)
      ⟨i,hi⟩ (by dsimp;omega)
  exact ((Rule30.Stride.sound (target:=0) (k:=1) (ds:=Rule30.Stride.parse "3")
    f (by decide +kernel)) 0 (by decide)).symm

private theorem contact4 (d : Nat)
    (l : Lane .right x (97+101*d) (-163-101*d)) :
    frame x 4 (-169-101*d)=false := by
  have f : Rule30.Packet.Has x (-169-101*d) 9 106 := by
    intro i hi
    by_cases p : i<6
    · rw [l.early _ (by omega),stock,bit.same (j:=95+(-169+i)+11*97) (by omega)]
      exact (show ∀ k : Fin 6, (106:Nat).testBit k.val=stock 97 (-169+k.val) by
        decide +kernel) ⟨i,p⟩
    rw [show (-169:Int)-101*d+i= -163-101*d+↑(i-6:Nat) by omega,l.2.1.1 _ (by change _<5;omega)]
    exact (show ∀ k : Fin 9, 6≤k.val →
      (106:Nat).testBit k.val=(17:Nat).testBit (k.val-6) by decide +kernel)
      ⟨i,hi⟩ (by dsimp;omega)
  have v := ((Rule30.Stride.sound (target:=0) (k:=1) (ds:=Rule30.Stride.parse "31")
    f (by decide +kernel)) 0 (by decide)).symm
  rw [Int.natCast_zero,Int.add_zero] at v
  exact v

private theorem crest (h : Burst x 0) : run x 101 (-74)=false := by
  have a : Lane .right (frame x 98) 98 (-174) := by
    have u := (h.lane.right 1).1
    rw [←Ruler.add] at u
    exact u
  have c := contact3 a
  rw [←Ruler.add,frame] at c
  exact c

private theorem dip (h : Burst x q)
    (e : (q=1 ∧ t=101) ∨ (q=0 ∧ t=202)) : run x t (-68)=false := by
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have u := (h.lane.right 6).1
    rw [←Ruler.add] at u
    have c := contact4 (x:=frame x 97) 0 u
    rw [←Ruler.add,frame] at c
    exact c
  have u := (h.lane.right 11).1
  rw [←Ruler.add] at u
  have c := contact4 (x:=frame x 198) 1 u
  rw [←Ruler.add,frame] at c
  exact c

theorem Burst.missing (h : Burst x q) (l : 0<t) (e : t%101=0)
    (w : run x t (-74)=true) : run x t (-68)=false := by
  by_cases f : (q=1 ∧ t=101) ∨ (q=0 ∧ t=202)
  · exact dip h f
  have g : ¬(q=0 ∧ t=101) := by
    rintro ⟨rfl,rfl⟩
    rw [crest h] at w
    contradiction
  have a := (show ∀ s : State, wait s≤88 by decide +kernel) q
  have b : (-68:Int)-t< -810+(place q:Int)-9*↑((t-wait q)/10+1:Nat)+2 := by
    rcases cases4 q with rfl|rfl|rfl|rfl
    · rw [show place 0=645 by rfl,show wait 0=88 by rfl]
      have nt : t≠101 := fun p => g ⟨rfl,p⟩
      have ns : t≠202 := fun p => f (.inr ⟨rfl,p⟩)
      omega
    · rw [show place 1=701 by rfl,show wait 1=37 by rfl]
      have nt : t≠101 := fun p => f (.inl ⟨rfl,p⟩)
      omega
    · rw [show place 2=712 by rfl,show wait 2=36 by rfl]
      omega
    · rw [show place 3=723 by rfl,show wait 3=35 by rfl]
      omega
  rw [clipped h (by omega) (by omega) b,stock,bit.same (j:=95-68) (by omega)]
  decide

private theorem signature (u : Fin 101) :
    (∀ i : Fin 12,bit (95+(-820+i.val)+10*u.val)=bit (95+(-820+i.val))) → u.val=0 :=
  by decide +revert +kernel

theorem Burst.gap {r : State} (a : Burst x q) (b : Burst y r)
    (same : ∀ j ≥ (-820:Int), run x t j=y j) : t=0 := by
  have e : t%101=0 := by
    apply signature ⟨t%101,by omega⟩
    intro i
    have s := same (-820+i.val) (by omega)
    rw [a.lower _ (by omega),b.west _ (by omega),stock,stock] at s
    dsimp only
    rw [bit.same (j:=95+(-820+i.val)+10*↑(t%101:Nat)) (i:=95+(-820+i.val-↑t)+11*t)
      (by omega)] at s
    simp only [Int.natCast_zero,Int.mul_zero,Int.add_zero] at s
    exact s
  by_cases t0 : t=0
  · exact t0
  have w : run x t (-74)=true := by
    rw [same _ (by omega),b.west _ (by omega)]
    decide
  have v := a.missing (by omega) e w
  rw [same _ (by omega),b.flag] at v
  contradiction

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Watch
