import Rule30.ForwardLoomBraidBell110LinkIntervention

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

def contact := run (seed true) 20134
def cancel (x : Row) (i : Int) : Row := fun j => x j ^^ decide (j=i)
def alternate (x : Row) (t : Nat) := if t<20134 then run (seed true) t else run x (t-20134)
def Canceled (x : Row) := (∀i : Int,i<8 → x i=contact i) ∧ read (view x 6)=false
def replacePin := cancel contact 10

variable {x : Row} {i : Int} {t : Nat}

theorem cancelDiff (x : Row) (i j : Int) : cancel x i j ≠ x j ↔ j=i := by
  rw [cancel]
  cases x j <;> simp

theorem actualFace : face (run (seed true) period)=view contact 6 := by
  rw [face,←run_add];rfl

theorem Canceled.ready (h : Canceled x) : LeftEq (view x 6) (wire true) ∧ header (view x 6) := by
  have a := (later true).front
  rw [actualFace] at a
  constructor
  · intro i l
    rw [view,h.1 _ (by omega)]
    exact a.1 i l
  intro j l
  rw [view,h.1 _ (by omega)]
  exact a.2 j l

theorem Canceled.endRow (h : Canceled x) : End (run x 24) false := by
  obtain ⟨cmd,k⟩ := readied safeFinal (y:=Bell110.send.load pause) h.ready.1
  have z := Relay.act (k:=4) cmd (packet h.ready.2) (by decide) (testFinal _ _ _)
  have e : finalOp.turn (view x 6)=run x 7 := by
    funext i
    change run (view x 6) 7 (i+7-13)=run x 7 i
    rw [view_run,view]
    congr 1;omega
  rw [e] at z k
  change Has (run x 7) 0 8 (byte (read (view x 6))) at z
  rw [h.2] at z
  obtain ⟨u,s⟩ := readied Bell110.safeSend (y:=pause) k
  have b := Relay.act (k:=9) u z (by decide) (testSend _)
  have f : Bell110.send.turn (run x 7)=view (run x 24) (-9) := by
    funext i
    change run (run x 7) 17 (i+17-26)=run x 24 (-9+i)
    rw [←run_add,show i+17-26= -9+i by omega]
  rw [f] at b s
  exact ⟨s,encoded b⟩

theorem Canceled.same (h : Canceled x) (u : t<20170) :
    alternate x t sensor=run (seed true) t sensor := by
  rw [alternate]
  split
  · rfl
  rename_i g
  have e : run x (t-20134) sensor=run contact (t-20134) sensor := by
    apply light_cone
    intro j _ l
    exact h.1 j (by unfold sensor at l;omega)
  rwa [contact,←run_add,Nat.add_sub_of_le (by omega)] at e

theorem Canceled.quiet (h : Canceled x) (t : Nat) :
    ¬Cert.detector.fires (alternate x t) ∧
    ¬Matches (fun u => alternate x u sensor) t := by
  have e : ¬Matches (fun u => alternate x u sensor) t := by
    intro r
    by_cases l : t<20158
    · have a : mark (seed true) t := by
        intro j
        exact (h.same (t:=t+j.val) (by omega)).symm.trans (r j)
      have := ((physical true t).2.mp a).1
      omega
    have a : mark (run x 24) (t-20158) := by
      intro j
      have z := r j
      change alternate x (t+j.val) sensor=_ at z
      rw [alternate,if_neg (by omega),show t+j.val-20134=24+(t-20158+j.val) by omega,run_add] at z
      exact z
    exact Bool.noConfusion ((h.endRow.vertical _).mp a).2
  refine ⟨?_,e⟩
  intro r
  rw [alternate] at r
  split at r
  · have := ((physical true t).1.mp r).1
    omega
  apply e
  intro j
  have z := Cert.implies r j
  change alternate x (t+j.val) sensor=_
  rw [alternate,if_neg (by omega),show t+j.val-20134=t-20134+j.val by omega]
  exact z

theorem pin : Canceled replacePin := by
  constructor
  · intro j l
    rw [replacePin,cancel,decide_eq_false (by omega),Bool.xor_false]
  have a : contact 9=false := (flag 0 (by decide)).symm
  have b : contact 10=true := (flag 1 (by decide)).symm
  change (if replacePin 9 then replacePin 8 else replacePin 10)=false
  simp [replacePin,cancel,a,b]

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
