import Rule30.TagRelayApexBraidRead
import Rule30.RecurrentWrite

/-! A Y written by the phase-one append reaches the phase-two
head. Clear just that high in its 38-cell physical message. The
same installed command now leaves the two old zeros untouched
and skips the X. No intervention is used in the ordinary run. -/
namespace Rule30.TagRelay.Apex.Braid.Cut
open HiddenTile.Holly.Home.Sixteen (Ready phase orbit)
open HiddenTile.Fir (view)
open ForwardLoom.Bobbin (X Y)
open Rule30.Packet (Has)
open Routing.Op (LeftEq)
open Recurrent (toggle)

def edit (x : Row) := toggle (run x 51994) 174
def after (x : Row) := run (edit x) 404
def finish (x : Row) := run (edit x) 36024

variable {x : Row}

theorem sole (x : Row) (j : Int) : edit x j≠run x 51994 j ↔ j=174 :=
  Recurrent.toggle_one _ _ _

theorem high (g : Prepared x 2) : run x 51994 174=true := head g 2

theorem input (g : Prepared x 2) :
    LeftEq (view (edit x) 172) (Key2.supply (carry 9 (control 3))) ∧
    Has (view (edit x) 172) 0 38 (message 1 ^^^ (1 <<< 2)) := by
  have z : Ready (run x 34932) (Key2.finish.issue 9 (control 3)) 1 := ready g 2
  have a := message_at z (far 9)
  have p : view (run (run x 34932) (3522+10*distance 9)) (↑(distance 9)-1182)=
      view (run x 51994) 172 := by rw [←run_add];rfl
  rw [p] at a
  constructor
  · intro j l
    rw [view,edit,toggle,if_neg (by omega)]
    exact a.1 _ l
  have h := Recurrent.changed a.2 2
  have e : toggle (view (run x 51994) 172) (0+↑(2:Nat))=view (edit x) 172 := by
    funext j
    simp [edit,view,toggle,show 172+j=174 ↔ j=2 by omega]
  rwa [e] at h

theorem skipped (g : Prepared x 2) :
    Ready (after x) (control 3) (label 3 0) := by
  have a := input g
  have v := Key2.cleared a.1 a.2
  have b := HiddenTile.Holly.Home.Sixteen.Ready.after (k:=9) (y:=control 3) v
  have p : orbit (view (run (view (edit x) 172) 260) (-109)) 9=after x := by
    funext j
    rw [orbit,HiddenTile.Fir.view_run,HiddenTile.Fir.view_run,HiddenTile.Fir.view_run,
      ←run_add,view,view,view,after]
    congr 1 <;> omega
  rw [p] at b
  exact b

theorem drained (g : Prepared x 2) : Prepared (finish x) 8 := by
  have a := skipped g
  have b := (program 3).send (y:=control 4) (i:=label 3 0) (x:=after x)
    ⟨a.base.trans (Stream.installed program 3),a.word⟩
  have c := (program 4).send (y:=control 5) (x:=run (after x) (program 3).cost)
    (i:=label 4 0) ⟨b.base.trans (Stream.installed program 4),b.word⟩
  rw [after,←run_add,←run_add,show control 5=control 0 from repeats.tape] at c
  exact c

/-- The physical packet after the edit reads 00. Its undisturbed
counterpart reads 00X. This checks the retained suffix independently
of the eventual halt signal. -/
theorem tail (g : Prepared x 2) :
    read x 3=[false,false]++X ∧
    decode 3 (raw (run (after x) (date 3)) 3)=[false,false] := by
  have a := skipped g
  have b : Ready (after x) (Key3.finish.issue 12 (control 4)) (label 3 0) :=
    ⟨a.base.trans (Stream.installed program 3),a.word⟩
  have v := (message_at b (far _)).2
  have m : Has (run (after x) (date 3)) (origin 3) 38 (message (label 3 0)) := by
    simpa only [Has,view,Int.zero_add] using v
  rw [readout g,recover m]
  exact ⟨rfl,rfl⟩

theorem restart (g : Prepared x 1) (m : Nat) : Prepared (run x (176036*m)) 1 := by
  induction m with
  | zero => exact g
  | succ m ih =>
    rw [Nat.mul_succ,show 176036=88018+88018 by decide,run_add,run_add]
    exact periodic (periodic ih)

def lap (x : Row) (m : Nat) := run x (176036*m)
def daughter (x : Row) (m : Nat) := run (lap x m) 88018

theorem feedback (g : Prepared x 1) (m : Nat) :
    let u := lap x m
    let v := daughter x m
    read u 2=[false,false,false]++Y ∧ read u 5=Y ∧
    read v 2=[true,false,false] ∧ run v 51994 174=true ∧
    (∀j,edit v j≠run v 51994 j ↔ j=174) ∧
    read v 3=[false,false]++X ∧
    decode 3 (raw (run (after v) (date 3)) 3)=[false,false] ∧
    Prepared (run v 88018) 1 ∧ Prepared (finish v) 8 := by
  have p : Prepared (lap x m) 1 := restart g m
  have q : Prepared (daughter x m) 2 := periodic p
  dsimp only
  rw [readout p,readout p,readout q]
  exact ⟨rfl,rfl,rfl,high q,sole _,(tail q).1,(tail q).2,periodic q,drained q⟩

end Rule30.TagRelay.Apex.Braid.Cut
