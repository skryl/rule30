import Rule30.ForwardLoomBraidBell110LinkTrip

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

open Plan.Packed (pack pack_bit pack_lt join)
open Packet (evolve)
def pass := run (seed true) 20130
def replaceArrival := cancel pass 8
def inbound := run replaceArrival 4
def changedHistory (t : Nat) :=
  if t<20130 then run (seed true) t else run replaceArrival (t-20130)
def trackRow (u : Nat) := join 1 2 u (inter true)
def afterEdit (u : Nat) := evolve (trackRow u ^^^ (1<<<8)) 4

theorem passBits : Has pass 2 18 (inter true) := by
  have r := (((later true).launch (m:=10) (again true)).after 9046 (m:=18) (by decide)).replace
    (by decide) (earlyOK true)
  intro i l
  have z := r i l
  rw [active,view_run,←run_add,←run_add,view,
    show (-818:Int)+(-8226+↑(9046:Nat)+↑i)=2+↑i by omega] at z
  exact z

theorem passFull : ∃u : Fin 4,Has pass 0 20 (trackRow u.val) := by
  let a := fun i : Nat => pass (0+↑i)
  have z : Has pass 0 2 (pack a 2) := by intro j l;simp [pack_bit,l,a]
  exact ⟨⟨pack a 2,pack_lt a 2⟩,z.append passBits⟩

theorem modified {u : Nat} (g : Has pass 0 20 (trackRow u)) :
    Has inbound 4 12 (afterEdit u) := by
  have q : Has replaceArrival 0 20 (trackRow u ^^^ (1<<<8)) := by
    intro j l
    rw [replaceArrival,cancel,Nat.testBit_xor,g j l,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
    simp only [show 8=j ↔ (0:Int)+↑j=8 by omega]
  exact q.after 4 (by decide)

theorem table : ∀u : Fin 4,
    (∀i : Fin 4,(evolve (trackRow u.val) 4).testBit i.val=(afterEdit u.val).testBit i.val) ∧
    (afterEdit u.val).testBit 4=false ∧ (afterEdit u.val).testBit 5=true := by
  decide +kernel

theorem arrival : Canceled inbound := by
  obtain ⟨u,g⟩ := passFull
  have r := modified g
  constructor
  · intro i l
    have e : contact=run pass 4 := by rw [contact,pass,←run_add]
    rw [e]
    by_cases b : i<4
    · apply light_cone
      intro j _ v
      rw [replaceArrival,cancel,decide_eq_false (by omega),Bool.xor_false]
    let j := (i-4).toNat
    have z := (g.after 4 (m:=12) (by decide)) j (by unfold j;omega)
    rw [show i=4+↑j by unfold j;omega]
    exact (r j (by unfold j;omega)).symm.trans
      (((table u).1 ⟨j,by unfold j;omega⟩).symm.trans z)
  have a : inbound 8=false := (r 4 (by decide)).symm.trans (table u).2.1
  have b : inbound 9=true := (r 5 (by decide)).symm.trans (table u).2.2
  change (if inbound 9 then inbound 8 else inbound 10)=false
  rw [a,b]
  rfl

theorem joined (t : Nat) (l : 20134≤t) :
    changedHistory t=alternate inbound t := by
  rw [changedHistory,alternate,if_neg (by omega),if_neg (by omega),inbound,
    ←run_add,show 4+(t-20134)=t-20130 by omega]

theorem suppressed (t : Nat) :
    ¬Cert.detector.fires (changedHistory t) ∧
    ¬Matches (fun u => changedHistory u sensor) t := by
  have e (u : Nat) (j : Int) (l : j≤ -872) :
      changedHistory u j=alternate inbound u j := by
    by_cases g : 20134≤u
    · rw [joined _ g]
    rw [alternate,if_pos (by omega),changedHistory]
    split
    · rfl
    rw [show u=20130+(u-20130) by omega,run_add]
    have z : run replaceArrival (u-20130) j=run pass (u-20130) j := by
      apply light_cone
      intro k _ v
      rw [replaceArrival,cancel,decide_eq_false (by omega),Bool.xor_false]
    rw [show 20130+(u-20130)-20130=u-20130 by omega,z]
    rfl
  obtain ⟨a,b⟩ := arrival.quiet t
  constructor
  · intro h
    rw [Cert.fires] at a h
    apply a
    intro i l
    rw [←e _ _ (by omega)]
    exact h i l
  intro h
  apply b
  intro i
  exact (e _ _ (by unfold sensor;omega)).symm.trans (h i)

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
