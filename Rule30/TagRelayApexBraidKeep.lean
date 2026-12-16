import Rule30.TagRelayApexBraidKeepCheck

/-! The recurring choices X and YY have the same suffix 00Y at
the phase-two read. Its high head appends X behind Y. Clearing
the high preserves Y, and a second port can reverse either choice. -/
namespace Rule30.TagRelay.Apex.Braid.Keep
open HiddenTile.Holly.Home.Sixteen (Nibble Ready phase orbit)
open HiddenTile.Fir (view)
open HiddenTile.Ivy.Fifo (Word)
open Rule30.Packet (Has)
open ForwardLoom.Bobbin (X Y)
open Routing.Op (LeftEq)
open Recurrent (toggle)

def root (b : Bool) : Role := if b then 7 else 1
def next (b : Bool) : Role := if b then 4 else 2
def encoded (b : Bool) : Nibble := if b then 4 else 3
def result (b : Bool) : Word := [false,false]++Y++if b then X else []
def edit (x : Row) (j : Nat) := toggle (run x 51994) (172+↑j)
def after (x : Row) (j : Nat) := run (edit x j) 404
def resume (x : Row) (j : Nat) := run (edit x j) 36024

variable {b c : Bool} {x : Row} {i : Nibble} {j : Nat}

theorem same_suffix (g : Prepared x (root b)) :
    read x 2=b::([false,false]++Y) ∧ run x 51994 174=b ∧ run x 51994 179=true ∧
    read x 3=result b ∧ Prepared (run x 88018) (next b) := by
  have e : (message (position (root b) 2)).testBit 7=true := by cases b <;> decide +kernel
  have p : run x 51994 179=true := ((arrived g 2) 7 (by decide)).symm.trans e
  rw [readout g,readout g]
  have h := head g 2
  have a := periodic g
  cases b <;> exact ⟨rfl,h,p,rfl,a⟩

theorem single (x : Row) (j : Nat) (s : Int) :
    edit x j s≠run x 51994 s ↔ s=172+↑j := Recurrent.toggle_one _ _ _

private theorem forward (g : Prepared x (root b))
    (h : ∀{z w : Row},LeftEq z (Key2.supply w) →
      Has z 0 38 (message (encoded b) ^^^ (1 <<< j)) →
      Ready (view (run z 260) (-109)) w i) :
    Ready (after x j) (control 3) (phase i 9) := by
  have z : Ready (run x 34932) (Key2.finish.issue 9 (control 3)) (encoded b) := by
    cases b <;> exact ready g 2
  have a := message_at z (far 9)
  have p : view (run (run x 34932) (3522+10*distance 9)) (↑(distance 9)-1182)=
      view (run x 51994) 172 := by rw [←run_add];rfl
  rw [p] at a
  have l : LeftEq (view (edit x j) 172) (Key2.supply (carry 9 (control 3))) := by
    intro v u
    rw [view,edit,toggle,if_neg (by omega)]
    exact a.1 _ u
  have w := Recurrent.changed a.2 j
  have e : toggle (view (run x 51994) 172) (0+↑j)=view (edit x j) 172 := by
    funext r
    simp [edit,view,toggle]
  rw [e] at w
  have v := HiddenTile.Holly.Home.Sixteen.Ready.after (k:=9) (y:=control 3) (h l w)
  have r : orbit (view (run (view (edit x j) 172) 260) (-109)) 9=after x j := by
    funext u
    rw [orbit,HiddenTile.Fir.view_run,HiddenTile.Fir.view_run,HiddenTile.Fir.view_run,
      ←run_add,view,view,view,after]
    congr 1 <;> omega
  rwa [r] at v

private theorem release (g : Ready (after x j) (control 3) (label 3 (root c))) :
    decode 3 (raw (run (after x j) (date 3)) 3)=result c ∧ Prepared (resume x j) (next c) := by
  have b : Ready (after x j) (Key3.finish.issue 12 (control 4)) (label 3 (root c)) :=
    ⟨g.base.trans (Stream.installed program 3),g.word⟩
  have v := (message_at b (far _)).2
  have m : Has (run (after x j) (date 3)) (origin 3) 38 (message (label 3 (root c))) := by
    simpa only [Has,view,Int.zero_add] using v
  rw [recover m]
  have q := (program 3).send (y:=control 4) (i:=label 3 (root c)) (x:=after x j) b
  have p := (program 4).send (y:=control 5) (x:=run (after x j) (program 3).cost)
    ⟨q.base.trans (Stream.installed program 4),q.word⟩
  rw [after,←run_add,←run_add,show control 5=control 0 from repeats.tape] at p
  cases c <;> exact ⟨rfl,p⟩

theorem removed (g : Prepared x (root true)) :
    decode 3 (raw (run (after x 2) (date 3)) 3)=[false,false]++Y ∧
      Prepared (resume x 2) 2 :=
  release (c:=false) (forward (i:=14) g effect4_2)

theorem reversed (g : Prepared x (root b)) :
    decode 3 (raw (run (after x 7) (date 3)) 3)=result (!b) ∧
      Prepared (resume x 7) (next (!b)) := by
  apply release (c:= !b)
  cases b
  · exact forward (i:=6) g effect3_7
  · exact forward (i:=14) g effect4_7

theorem double (g : Prepared x 3) : Prepared (run x 352072) (root true) := by
  have p := periodic (periodic (periodic (periodic g)))
  rw [←run_add,←run_add,←run_add] at p
  exact p

end Rule30.TagRelay.Apex.Braid.Keep
