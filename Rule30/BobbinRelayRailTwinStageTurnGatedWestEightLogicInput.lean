import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicLoop

/-!
Independent input wires for the running multiplexer. Each input
uses only positive copies. The eastern word beyond the first 21
sites is free and remains part of the growing register.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 9000
set_option maxHeartbeats 5200000

def SameLow (n u v : Nat) := ∀i<n,u.testBit i=v.testBit i

variable {u v n : Nat}

theorem stepLocal (c : Op) (h : SameLow (n+7) u v) :
    SameLow n (transfer c u) (transfer c v) := by
  have e (t i : Nat) (a : i+2*t<n+16) :
      (evolve (join 1 9 (token c) u) t).testBit i=(evolve (join 1 9 (token c) v) t).testBit i := by
    induction t generalizing i with
    | zero =>
      rw [evolve,evolve,show i=1*i+0 by omega]
      change bit 1 (join 1 9 (token c) u) i 0=bit 1 (join 1 9 (token c) v) i 0
      by_cases l : i<9
      · rw [join_left (by decide) l,join_left (by decide) l]
      rw [join_right (by omega),join_right (by omega)]
      simp only [bit,Nat.one_mul,Nat.add_zero]
      exact h _ (by omega)
    | succ t ih =>
      have r (w : Nat) := update_bit (L:=1) (i:=i) (j:=0) (evolve (join 1 9 (token c) w) t)
      simp only [bit,Nat.one_mul,Nat.add_zero] at r
      rw [evolve,evolve,r,r,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
  exact fun i a => e 8 i (by omega)

theorem fixPrefix (n v u : Nat) : SameLow n (join 1 n v u) v := by
  intro i h
  have a := join_left (L:=1) (j:=0) (x:=v) (y:=u) (by decide) h
  simpa only [bit,Nat.one_mul,Nat.add_zero] using a

theorem suffix (n v u i : Nat) (l : n≤i) :
    (join 1 n v u).testBit i=u.testBit (i-n) := by
  have a := join_right (L:=1) (j:=0) (x:=v) (y:=u) l
  simpa only [bit,Nat.one_mul,Nat.add_zero] using a

def patch (a b c : Bool) := 58640+5*a.toNat+576*b.toNat+32*c.toNat
def input (a b c : Bool) (u : Nat) := join 1 21 (patch a b c) u

theorem projection (a b c : Bool) (u i : Nat) :
    (input a b c u).testBit i=
      if i=0 ∨ i=2 then a else if i=6 ∨ i=9 then b else if i=5 then c
      else (input false false false u).testBit i := by
  by_cases l : i<21
  · rw [input,input,fixPrefix _ _ _ i l,fixPrefix _ _ _ i l]
    have e : ∀a b c,∀i : Fin 21,(patch a b c).testBit i.val=
        if i.val=0 ∨ i.val=2 then a else if i.val=6 ∨ i.val=9 then b else if i.val=5 then c
        else (patch false false false).testBit i.val := by decide +kernel
    exact e a b c ⟨i,l⟩
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),
    input,input,suffix _ _ _ _ (by omega),suffix _ _ _ _ (by omega)]

theorem access (a b c : Bool) (u : Nat) :
    let w := prepare (input a b c u)
    w.testBit 0=a ∧ w.testBit 4=b ∧ w.testBit 6=c := by
  have e : ∀a b c,
      let w := prepare (patch a b c)
      w.testBit 0=a ∧ w.testBit 4=b ∧ w.testBit 6=c := by decide +kernel
  have t : SameLow 7 (prepare (input a b c u)) (prepare (patch a b c)) :=
    stepLocal four (stepLocal three (fixPrefix _ _ _))
  dsimp only
  rw [t 0 (by decide),t 4 (by decide),t 6 (by decide)]
  exact e a b c

theorem visible (a b c : Bool) (u : Nat) :
    let x := Loop.row code (input a b c u)
    Rule30.run x 16 (-2)=a ∧ Rule30.run x 16 2=b ∧ Rule30.run x 16 4=c ∧
    Rule30.run x 24 (-3)=choose a b c := by
  let w := input a b c u
  have h (i : Nat) : Rule30.run (Loop.row code w) 16 (-2+↑i)=(prepare w).testBit i := by
    have q := field w (3*0+2) i
    rw [before] at q
    exact q
  obtain ⟨p,r,s⟩ := access a b c u
  refine ⟨(h 0).trans p,(h 4).trans r,(h 6).trans s,?_⟩
  have z := multiplexer w 0
  change Rule30.run (Loop.row code w) 24 (-3)=
    if Rule30.run (Loop.row code w) 16 4 then Rule30.run (Loop.row code w) 16 2
    else !Rule30.run (Loop.row code w) 16 (-2) at z
  rw [show Rule30.run (Loop.row code w) 16 4=c from (h 6).trans s,
    show Rule30.run (Loop.row code w) 16 2=b from (h 4).trans r,
    show Rule30.run (Loop.row code w) 16 (-2)=a from (h 0).trans p] at z
  exact z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic
