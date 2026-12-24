import Rule30.BobbinRelayRailTwentyThreeStrikeLayout

/-! The four simulated input pairs identify their four current values bijectively. Addressing the request table by the current bits therefore gives the real control at each pin, including for arbitrary later input data. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike.Three
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

theorem sameFirst (t : Nat) (a b c d : Bool) :
    (pins 0 t (unit a b) 0=pins 0 t (unit c d) 0) ↔ a=c := by
  have e := difference (a:=unit a b) (b:=unit c d) (i:=0) 0 t (fun _ h => by omega)
  exact (show ∀u v x y : Bool,(u ^^ v)=(x ^^ y) → (u=v ↔ x=y) by decide) _ _ _ _ e

theorem sameSecond (t : Nat) (a b d : Bool) :
    (pins 0 t (unit a b) 1=pins 0 t (unit a d) 1) ↔ b=d := by
  have e := difference (a:=unit a b) (b:=unit a d) (i:=1) 0 t (fun j h => by
    rw [show j=0 by omega];rfl)
  exact (show ∀u v x y : Bool,(u ^^ v)=(x ^^ y) → (u=v ↔ x=y) by decide) _ _ _ _ e

theorem chosen (t : Nat) (a b : Bool) :
    choose (table t) (pins 0 t (unit a b) 0) (pins 0 t (unit a b) 1)=packet a b t := by
  cases a <;> cases b <;>
    simp only [choose,table,literal _ _ _ 0 (by decide),literal _ _ _ 1 (by decide),
      beq_iff_eq,sameFirst,sameSecond,Bool.false_eq_true,if_true,if_false]

theorem reached (t : Nat) (x y : Bool) :
    ∃a b, choose (table t) x y=packet a b t ∧
      pins 0 t (unit a b) 0=x ∧ pins 0 t (unit a b) 1=y := by
  let s := undo 0 t (unit x y)
  have h : ∀j<2,unit (s 0) (s 1) j=s j := by
    intro j l
    rcases show j=0 ∨ j=1 by omega with q|q <;> subst j <;> rfl
  have p := preserve 0 t h
  have u := p 0 (by decide)
  have v := p 1 (by decide)
  have z : pins 0 t s=unit x y := right _ _ _
  rw [z] at u v
  refine ⟨s 0,s 1,?_,u,v⟩
  change pins 0 t (unit (s 0) (s 1)) 0=x at u
  change pins 0 t (unit (s 0) (s 1)) 1=y at v
  rw [←u,←v,chosen]

theorem firstControl (a : Data) (t : Nat) :
    request (table t).aa 0=toggle (active 0 a) 0 t := by
  dsimp only [table]
  rw [physical _ _ _ 0 (by omega)]
  exact stableGate _ _ _ _ (fun _ h => by omega)

theorem secondControl (a : Data) (t : Nat) :
    request (choose (table t) (pins 0 t a 0) false) 1=toggle (active 0 a) 1 t := by
  obtain ⟨b,c,u,h,_⟩ := reached t (pins 0 t a 0) false
  rw [u,physical _ _ _ 1 (by omega)]
  apply stableGate
  intro j l
  rw [show j=0 by omega,h]

theorem thirdControl (a : Data) (t : Nat) :
    request (choose (table t) (pins 0 t a 0) (pins 0 t a 1)) 2=toggle (active 0 a) 2 t := by
  obtain ⟨b,c,u,h,e⟩ := reached t (pins 0 t a 0) (pins 0 t a 1)
  rw [u,physical _ _ _ 2 (by omega)]
  apply stableGate
  intro j l
  rcases show j=0 ∨ j=1 by omega with v|v
  · rw [v,h]
  rw [v,e]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike.Three
