import Rule30.TwoReachFirstDense

/-!
A live one-cell inversion in ordinary physical coordinates. Its effect
on every later packet is exactly that of inverting the one command,
with no changes in the suffix of the input stream.
-/
namespace Rule30.Two.Reach.First.Dense
open Feedback.Five
open Feedback.Five.Serial (Input words)
open Recurrent (frame toggle translate)

def wire (i : Nat) : Int := -18*(i:Int)-1
def edited (f : Input) (s : State) (i : Nat) := toggle (run (row f s) (39*i)) (wire i)

theorem bit (f : Input) (s : State) (i j : Nat) (l : j<8) :
    run (row f s) (39*i) (j-18*(i:Int))=(packet (eval (words f i) s)).testBit j := by
  have h := ((visit f s i).2.data j l).symm
  rwa [frame,show 13*(3*i)=39*i by omega,
    show 0+(j:Int)-6*↑(3*i:Nat)=j-18*(i:Int) by omega] at h

private theorem shifted (f : Input) (s : State) (i : Nat) :
    toggle (frame (row f s) (3*i)) (-1)=fun x => edited f s i (x-18*(i:Int)) := by
  funext x
  rw [edited,toggle,toggle,frame,wire,show 13*(3*i)=39*i by omega,
    show x-6*↑(3*i:Nat)=x-18*(i:Int) by omega]
  split <;> split <;> first | rfl | omega

theorem changed (f : Input) (s : State) (u v : List Bool) (x : Bool)
    (e : words f (u.length+1+v.length)=u++x::v) (j : Nat) (l : j<8) :
    run (edited f s u.length) (39*(1+v.length)) (j-18*↑(u.length+1+v.length:Nat))=
      (packet (eval (u++(!x)::v) s)).testBit j := by
  let n := u.length+1+v.length
  have g : Live (row f s) (words f n) (tape (drop f n)) s :=
    ⟨fun i hi => ((start f s).base i hi).trans (load_eq f n i hi),(start f s).data⟩
  unfold n at g
  rw [e] at g
  have h := (g.execute.reverse.finish.data j l).symm
  rw [List.length_cons,frame,shifted,translate,
    show 13*(3*(v.length+1))=39*(1+v.length) by omega,
    show 0+(j:Int)-6*↑(3*(v.length+1):Nat)-18*u.length=j-18*↑(u.length+1+v.length:Nat) by omega] at h
  rw [compose]
  exact h

end Rule30.Two.Reach.First.Dense
