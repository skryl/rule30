import Rule30.DoubleTapePentDebitJob
import Rule30.TwoFiveFourthEdit

/-!
Physical intervention in the **data**, before the next command is
written. On an active zero pair the second digit enters in packet
four. Flipping any one of its four writes returns a nonzero phase
at the ordinary deadline, preserving the entire future lower tape.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Debit.Edit
open Two.Feedback
open Five.Fourth.Edit (Index pos age hole flip resume returned edited)
open Recurrent (frame translate toggle)
open Rewrite (Signal active)
set_option Elab.async false
set_option maxRecDepth 4096

def zero (k : Nat) : Chunk := ⟨k,[false,false],rfl⟩
def op (k : Nat) := (zero k).op false
def atGate (x : Row) (k : Nat) := frame ((op k).front (run x (k+1))) 5
def date (k : Nat) (i : Index) := k+157+age i
def drift (k : Nat) : Int := 74+↑k
def site (k : Nat) (i : Index) := pos i-drift k
def changed (x : Row) (k : Nat) (i : Index) := toggle (run x (date k i)) (site k i)
def phase (i : Index) := decode (returned i)

theorem time (k : Nat) : (zero k).time=3939+11*k := by
  change 3209+11*k+365*2=_
  omega

theorem bounds (k : Nat) (i : Index) : date k i≤(zero k).time := by
  rw [time]
  unfold date age
  omega

theorem high (i : Index) : active (phase i)=true ∧ (phase i).val≤2 := by decide +revert +kernel

theorem one (x : Row) (k : Nat) (i : Index) (j : Int) :
    changed x k i j≠run x (date k i) j ↔ j=site k i := Recurrent.toggle_one _ _ _

variable {x y : Row} {k : Nat}

theorem selected (l : Down x ((op k).make y)) (s : Signal x false) :
    (Five.Fourth.raw 2 false).Live (atGate x k) (supply (op k).drift y) 4 := by
  have a := (Rewrite.Pass.natural (p:=op k) l s).issued
  let g := Five.Fourth.raw 2 false
  change (g.seq (g.seq Five.Device.skip)).Live _ _ 2 at a
  exact (Five.Device.Live.split (Five.Device.Live.split a).2).1

theorem shift (x : Row) (k : Nat) (i : Index) (j : Int) :
    hole (atGate x k) i j=run x (date k i) (j-drift k) := by
  rw [Five.Fourth.Edit.hole,atGate,Rewrite.Pass.front,port,Three.Cards.port,
    ←Recurrent.frame_add,←Recurrent.frame_add]
  change run (frame (Front.shift (Rewrite.offset (run x (k+1)) k) (-2)) _) _ _=_
  unfold frame
  rw [translate,←run_add,
    show Front.shift (Rewrite.offset (run x (k+1)) k) (-2)=
      (fun j => run x (k+1) (j-(2+↑k))) by
      funext j;unfold Front.shift Rewrite.offset;congr 1;omega,
    translate,←run_add]
  congr 1 <;> simp only [date,drift] <;> omega

theorem last (l : Down x ((op k).make y)) (s : Signal x false) :
    run x (k+163) (-69-↑k)=true := by
  have a := (Five.Fourth.Carry.wire (p:=true) (b:=true) (d:=false) (selected l s)).2
  rw [Five.Fourth.read,show Five.Fourth.sign 2 3=false by decide,Bool.xor_false] at a
  change hole (atGate x k) 3 (pos 3)=true at a
  rw [shift,show date k 3=k+163 by unfold date;change k+157+6=_;omega,
    show pos 3-drift k= -69-↑k by unfold drift;change (5:Int)-(74+↑k)=_;omega] at a
  exact a

theorem shifted (x : Row) (k : Nat) (i : Index) :
    flip (atGate x k) i=fun a => changed x k i (a-drift k) := by
  funext a
  simp only [Five.Fourth.Edit.flip,changed,toggle,site,shift,
    show (a-drift k=pos i-drift k)=(a=pos i) by apply propext;omega]

theorem moved (x : Row) (k : Nat) (i : Index) :
    Five.Guarded.after (resume (atGate x k) i)
      (455+Quad.time (op k).drift) (611+Quad.cells (op k).drift)=
      run (changed x k i) ((zero k).time-date k i) := by
  have hd : (op k).drift=248+k := by
    change 188+k+6*10=248+k
    omega
  have t : age i≤6 := by unfold age;omega
  funext j
  rw [Five.Guarded.after,Front.shift,Ruler.frame,Five.Fourth.Edit.resume]
  unfold frame
  rw [translate,
    ←run_add]
  unfold Five.Fourth.Edit.exit
  rw [shifted,translate,←run_add,translate,hd,time]
  congr 1 <;> simp only [date,drift,Quad.time,Quad.cells] <;> omega

theorem reroute (l : Down x ((op k).make y)) (s : Signal x false) (i : Index) :
    let z := run (changed x k i) ((zero k).time-date k i)
    Down z y ∧ Mode z (phase i) := by
  have h := Pent.send (d:=(op k).drift) (q:=phase i) (y:=y)
      (x:=resume (atGate x k) i) (by rw [phase,encode_decode];exact edited (selected l s) i)
  dsimp only at h
  rwa [moved] at h

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Debit.Edit
