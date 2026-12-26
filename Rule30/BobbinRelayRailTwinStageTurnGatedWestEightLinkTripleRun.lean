import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLinkTripleData

/-!
A generated NAND is a direct input to the next Rule 30 step.
The third independent operand first reaches the intervening cell
on the same tick on which the NAND appears.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link.Triple
set_option Elab.async false
set_option maxHeartbeats 480000
set_option maxRecDepth 10000

theorem localRun {x : Row} {o : Int} {w : Nat} {u v e : Bool}
    (h : Strip x o 38 (raw u v e)) (a : East x o w) :
    Rule30.run x 16 (o-2)=u ∧
    Rule30.run x 24 (o-3)=v ∧ Rule30.run x 24 (o-3+3)=(!u) ∧
    Rule30.run x 32 (o-4)=(!(u && v)) ∧ Rule30.run x 32 (o-5)=(!e) ∧
    Rule30.run x 32 (o-6)=true ∧ Rule30.run x 33 (o-5)=(u && v && e) := by
  obtain ⟨p,q,r,s⟩ := checks u v e
  obtain ⟨j,k,l,m⟩ := heads u v e
  have b := reduced (m:=29) h p
  have c := reduced (m:=20) b q
  have d := reduced (m:=11) c r
  have f := reduced (m:=2) d s
  have y := load h j a
  have g := load b k y
  have t := load c l g
  have g0 := (g 0).trans (holds w u)
  have t0 := (t 0).trans (pins w u v).1
  have t3 := (t 3).trans (pins w u v).2
  have z := (pulse d m t).trans (gate w u v true)
  have f0 := (f 0 (by decide)).trans (show (pair e).testBit 0=true by cases e <;> rfl)
  have f1 := (f 1 (by decide)).trans (show (pair e).testBit 1=(!e) by cases e <;> rfl)
  simp only [←Rule30.run_add] at g0 t0 t3 z f0 f1
  rw [show o-1-1+↑(0:Nat)=o-2 by omega] at g0
  rw [show o-1-1-1+↑(0:Nat)=o-3 by omega] at t0
  rw [show o-1-1-1+↑(3:Nat)=o-3+3 by omega] at t3
  rw [show o-1-1-1-1=o-4 by omega,Bool.xor_true] at z
  rw [show o-1-1-1-1-↑(2:Nat)+↑(0:Nat)=o-6 by omega] at f0
  rw [show o-1-1-1-1-↑(2:Nat)+↑(1:Nat)=o-5 by omega] at f1
  refine ⟨g0,t0,t3,z,f1,f0,?_⟩
  change Rule30.step (Rule30.run x (8+8+8+8)) (o-5)=_
  rw [Rule30.step,show o-5-1=o-6 by omega,show o-5+1=o-4 by omega,f0,f1,z]
  cases u <;> cases v <;> cases e <;> rfl

theorem firing (d : Nat) (u v e : Bool) (w : Nat) :
    let x := board d u v e w
    let n := distance d
    let t := 8*(n+3)
    let p : Int := -↑n-3
    pin x (n+1) 0=u ∧ pin x (n+2) 0=v ∧ pin x (n+2) 3=(!u) ∧
    Rule30.run x t p=(!(u && v)) ∧ Rule30.run x t (p-1)=(!e) ∧
    Rule30.run x t (p-2)=true ∧ Rule30.run x (t+1) (p-1)=(u && v && e) := by
  have h := localRun (data d u v e w)
    (control d u v e w (distance d-1) 1 (by unfold distance;omega)).2
  simp only [←Rule30.run_add] at h
  let n := distance d
  have b : 1≤n := by unfold n distance;omega
  dsimp only [pin]
  rw [show 8*(n-1)+16=8*(n+1) by omega,show 8*(n-1)+24=8*(n+2) by omega,
    show 8*(n-1)+32=8*(n+3) by omega,show 8*(n-1)+33=8*(n+3)+1 by omega,
    show -↑(n-1:Nat)-2=(0:Int)-↑(n+1:Nat)+↑(0:Nat) by omega,
    show -↑(n-1:Nat)-3=(0:Int)-↑(n+2:Nat)+↑(0:Nat) by omega,
    show -↑(n-1:Nat)-4= -↑n-(3:Int) by omega,
    show -↑(n-1:Nat)-5= -↑n-(3:Int)-1 by omega,
    show -↑(n-1:Nat)-6= -↑n-(3:Int)-2 by omega] at h
  simpa using h

/-- The rightmost influence of the fresh operand reaches the
western neighbor on the tick of the NAND, then the contact. -/
theorem cause (d : Nat) (u v : Bool) (w t : Nat) :
    let a := board d u v false w
    let b := board d u v true w
    Split (Rule30.run a t) (Rule30.run b t) (-9*↑(distance d)-28+↑t) := by
  apply diverge
  constructor
  · have f (e : Bool) : board d u v e w (-9*↑(distance d)-28)=e := by
      rw [board,if_pos (by omega)]
      simp only [show ((-1:Int)-(-9*↑(distance d)-28)).toNat=9*distance d+27 by omega,
        if_pos (show 9*distance d≤9*distance d+27 ∧ 9*distance d+27<9*distance d+29 by omega),
        Nat.add_sub_cancel_left]
      rfl
    rw [f,f]
    decide
  intro i l
  rw [board,board]
  by_cases h : i<0
  · rw [if_pos h,if_pos h]
    dsimp only
    split
    · have g : ∀j : Fin 27,literal u v false j.val=literal u v true j.val := by
        cases u <;> cases v <;> decide +kernel
      exact g ⟨(-1-i).toNat-9*distance d,by omega⟩
    rfl
  rw [if_neg h,if_neg h]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Link.Triple
