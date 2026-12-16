import Rule30.TagRelayApexConjoinRun
import Rule30.RecurrentWrite

/-! Toggle only the live head at command 8. With a=1 this
exchanges 10 and 11 in both directions. The old suffix remains
001000, with either zero or one more zero at the end. The high
in a later generated Y now arrives one command earlier or later. -/
namespace Rule30.TagRelay.Apex.Conjoin.Flip
open HiddenTile.Holly.Home.Sixteen (Nibble Ready phase orbit)
open HiddenTile.Fir (view)
open Rule30.Packet (Has)
open ForwardLoom.Bobbin (X Y)
open Routing.Op (LeftEq)
open Recurrent (toggle)

def seed (b : Bool) := entry true b
def encoded (b : Bool) : Nibble := if b then 11 else 6
def edit (x : Row) := toggle (run x 152264) 165
def after (x : Row) := run (edit x) 372
def resume (x : Row) := run (edit x) 17408

variable {b : Bool} {x : Row} {i : Nibble}

theorem sole (x : Row) (j : Int) : edit x j≠run x 152264 j ↔ j=165 :=
  Recurrent.toggle_one _ _ _

theorem head (g : Prepared x (seed b)) : run x 152264 165=b := by
  cases b <;> exact Conjoin.head g 8

private theorem forward (g : Prepared x (seed b))
    (h : ∀{z w : Row},LeftEq z (Key8.supply w) →
      Has z 0 38 (message (encoded b) ^^^ (1 <<< 7)) →
      Ready (view (run z 260) (-109)) w i) :
    Ready (after x) (control 9) (phase i 7) := by
  have z : Ready (run x 135342) (Key8.finish.issue 7 (control 9)) (encoded b) := by
    cases b <;> exact ready g 8
  have a := message_at z (far 7)
  have p : view (run (run x 135342) (3522+10*distance 7)) (↑(distance 7)-1182)=
      view (run x 152264) 158 := by rw [←run_add];rfl
  rw [p] at a
  have l : LeftEq (view (edit x) 158) (Key8.supply (carry 7 (control 9))) := by
    intro v u
    rw [view,edit,toggle,if_neg (by omega)]
    exact a.1 _ u
  have w := Recurrent.changed a.2 7
  have e : toggle (view (run x 152264) 158) (0+↑(7:Nat))=view (edit x) 158 := by
    funext r
    simp [edit,view,toggle,show 158+r=165 ↔ r=7 by omega]
  rw [e] at w
  have v := HiddenTile.Holly.Home.Sixteen.Ready.after (k:=7) (y:=control 9) (h l w)
  have r : orbit (view (run (view (edit x) 158) 260) (-109)) 7=after x := by
    funext u
    rw [orbit,HiddenTile.Fir.view_run,HiddenTile.Fir.view_run,HiddenTile.Fir.view_run,
      ←run_add,view,view,view,after]
    congr 1 <;> omega
  rwa [r] at v

theorem changed (g : Prepared x (seed b)) :
    Ready (after x) (control 9) (label 9 (seed (!b))) := by
  cases b
  · exact forward (i:=10) g Key8.changed2
  · exact forward (i:=11) g Key8.changed4

theorem restored (g : Prepared x (seed b)) :
    Prepared (resume x) (turn (seed (!b))) := by
  have a := changed g
  have q := (program 9).send (y:=control 10) (i:=label 9 (seed (!b))) (x:=after x)
    ⟨a.base.trans (Stream.installed program 9),a.word⟩
  rw [after,←run_add,show control 10=control 0 from repeats.tape] at q
  cases b <;> exact q

def suffix (b : Bool) := Y++[false]++if b then [false] else []
def altered (x : Row) := decode 9 (raw (run (after x) (date 9)) 9)

theorem preserved (g : Prepared x (seed b)) :
    read x 8=b::(Y++[false]) ∧ read x 9=suffix b ∧ altered x=suffix (!b) := by
  have a := changed g
  have u : Ready (after x) (Key9.finish.issue 4 (control 10)) (label 9 (seed (!b))) :=
    ⟨a.base.trans (Stream.installed program 9),a.word⟩
  have v := (message_at u (far _)).2
  have m : Has (run (after x) (date 9)) (origin 9) 38 (message (label 9 (seed (!b)))) := by
    simpa only [Has,view,Int.zero_add] using v
  rw [readout g,readout g,altered,recover m]
  cases b <;> exact ⟨rfl,rfl,rfl⟩

theorem live (g : Prepared x (seed b)) (n : Nat) :
    read (resume x) n=queue (seed (!b)) (10+n) := by
  rw [readout (restored g),queue_later]

theorem turn_again (g : Prepared x (seed b)) :
    read (resume x) 2=(if b then [false,false,false] else [false,false,false,false])++Y ∧
    run (resume x) (clock 7+date 7) (origin 7+7)=b ∧
    read (resume x) 8=(if b then [false,false]++X else [true,false,false]) := by
  have h := Conjoin.head (restored g) 7
  rw [live g,live g]
  cases b <;> exact ⟨rfl,h,rfl⟩

theorem alarm (g : Prepared x (seed b)) (dense : Bool) (t : Nat) :
    Beacon.found false dense (resume x) t ↔
      b=false ∧ ∃n,12≤n ∧ t=clock n+2109 := by
  rw [Conjoin.alarm (restored g)]
  simp only [←queue_later]
  simp only [queue,seed,literal,and_iff]
  cases b <;> simp [and_comm,show ∀n : Nat,22≤10+n ↔ 12≤n by intro;omega]

end Rule30.TagRelay.Apex.Conjoin.Flip
