import Rule30.SuccinctWestDockAlarm

/-! Local dependence of the two successive reads. The auxiliary row
in each implication ranges over possible inputs to *one* light cone.
No change to the launched orbit is required. -/
namespace Rule30.Succinct.West.Wave.Dock
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 8192
attribute [local irreducible] Rule30.run

def feed (a : Nat) (z : Bool) := if a.testBit 13=z then a else a ^^^ 2^13
def cone (u v z : Bool) := feed (evolve (pulse (seed u v)) 1072) z

theorem sensitive : ∀u v z : Bool,
    (evolve (cone u v z) 372).testBit 0=z ∧
    ((∀i : Fin 5,(evolve (cone u v z) 372).testBit i.val=false) ↔ z=false) := by
  decide +kernel

theorem fed (a : Nat) (z : Bool) (i : Nat) :
    (feed a z).testBit i=if i=13 then z else a.testBit i := by
  unfold feed
  by_cases b : a.testBit 13=z
  · rw [if_pos b]
    split
    · subst i;exact b
    rfl
  rw [if_neg b,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases l : i=13
  · subst i
    cases e : a.testBit 13 <;> cases z <;> simp_all
  simp [l,Ne.symm l]

variable {x y : Row} {u v : Bool}

theorem transfer (h : View x (-1444) (seed u v))
    (a : ∀i : Int,-895≤i → i≤177 → i≠ -894 → y i=run x 536 i) :
    run y 536 (-359)=y (-894) := by
  have w := gate h
  have f := Packet.step w
  let r : Row := fun i => if i≤177 then y i else run x 536 i
  have agree : run y 536 (-359)=run r 536 (-359) :=
    light_cone fun j _ b => (if_pos (show j≤177 by omega)).symm
  have e : Packet.Holds r (-895) u v false (y (-894)) (Packet.second v false false false) := by
    constructor
    · intro i l
      have p := f.1 i l
      change run x 536 (-895+↑i)=_ at p
      have eq : ∀(r s t z : Bool) (j : Fin 7),
          (Packet.data r s false t (Packet.second s false false false)).testBit j.val=
          if j.val=1 then t else
          (Packet.data r s false z (Packet.second s false false false)).testBit j.val := by
        decide +kernel
      unfold r
      rw [if_pos (by omega), eq u v _ (Packet.result u v false) ⟨i,l⟩]
      by_cases q : i=1
      · subst i;rfl
      rw [if_neg q,a _ (by omega) (by omega) (by omega),p]
    intro i
    unfold r
    split
    · rw [a _ (by omega) (by omega) (by omega)]
      exact f.2 i
    exact f.2 i
  have p := (Packet.pins (Packet.step e)).1
  change run r 536 (-359)=_ at p
  rw [agree,p]
  cases v <;> cases y (-894) <;> rfl

theorem receiver (h : View x (-1444) (seed u v))
    (a : ∀i : Int,-372≤i → i≤376 → i≠ -359 → y i=run x 1072 i) :
    run y 372 0=y (-359) ∧ (alarm.fires (run y 372) ↔ y (-359)=false) := by
  have p (i : Nat) (l : i<749) :
      (cone u v (y (-359))).testBit i=y (-372+↑i) := by
    rw [cone,fed]
    by_cases q : i=13
    · subst i;rfl
    rw [if_neg q,a _ (by omega) (by omega) (by omega)]
    exact (probe h 1072 i (by omega)).symm
  have c (i : Nat) (l : i<5) :
      (evolve (cone u v (y (-359))) 372).testBit i=run y 372 ↑i := by
    rw [clock y (-372) _ _ p 372 i (by omega)]
    congr 1
    omega
  have z := sensitive u v (y (-359))
  refine ⟨(c 0 (by decide)).symm.trans z.1,?_⟩
  rw [fires,←z.2]
  exact ⟨fun f i => (c _ i.isLt).trans (f _ i.isLt),
    fun f i l => (c i l).symm.trans (f ⟨i,l⟩)⟩

theorem path (k : Nat) (u v : Bool) :
    let x := board k u v
    let d := 68608*k
    run x (d+536) (-894)=(u && v) ∧
    run x (d+1072) (-359)=run x (d+536) (-894) ∧
    run x (date k) 0=run x (d+1072) (-359) ∧
    (alarm.fires (run x (date k)) ↔ run x (d+1072) (-359)=false) := by
  have h := finalView (start k u v)
  have f := (Packet.handoff (gate h)).1
  have b := transfer (y:=run (run (board k u v) (68608*k)) 536) h (fun _ _ _ _ => rfl)
  have c := receiver (y:=run (run (board k u v) (68608*k)) 1072) h (fun _ _ _ _ => rfl)
  rw [←run_add,Packet.result,Bool.false_xor] at f
  rw [←run_add,←run_add,←run_add] at b c
  exact ⟨f,b,c⟩

end Rule30.Succinct.West.Wave.Dock
