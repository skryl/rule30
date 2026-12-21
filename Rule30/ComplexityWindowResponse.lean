import Rule30.ComplexityWindowRigidity

/-!
Even widely separated counts cannot select different control bits after
a long exact preparation. Only two input-output pairs are required.
No restriction is placed on the two prescribed output counts.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
namespace Field.Lift.Window
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

variable {pack : Tape → Tape} {w d j k r i m n l p : Nat} {x y s : Tape} {a b c : Bool}

theorem waitFor (stock : Installed pack w r) (later : Placed pack w j k)
    (large : 47*w+22≤12*j) (h : Running x n (i+l) a) (e : drop x n=pack s) :
    drop (steps x (12*i)) n=pack (fillTrace (stack i) s) := by
  rw [Repeat.before,show trace _ _ _=_ from h.pulses.split.1,e]
  exact commuteForward stock later large s i

theorem afterDelay (stock : Installed pack w r) (later : Placed pack w j k)
    (large : 47*w+22≤12*j) (low : Responds pack w d l a p c)
    (hn : 2≤n) (h : Running x n (i+l) a) (e : drop x n=pack s) :
    Running (steps (steps x d) (12*i)) (n+w) p c ∧
    drop (steps (steps x d) (12*i)) (n+w)=fillTrace (stack i) s := by
  have u := low hn h.delay (waitFor stock later large h e)
  rw [←steps_add,Nat.add_comm (12*i),steps_add] at u
  exact u

theorem forwards (stock : Installed pack w r) (later : Placed pack w j k)
    (large : 47*w+22≤12*j) (low : Responds pack w d l a p c)
    (high : Responds pack w d (i+l) a m b)
    (hn : 2≤n) (h : Running x n (i+l) a) (e : drop x n=pack s) :
    Distance (steps x d) (n+w) i := by
  apply History.faithful
  intro t
  let v := Rec.concat x n (pack t)
  have eq : ∀q<n+w,x q=v q := concatenate stock e
  have u := Machine.Fixed.localState hn h (y:=v) (fun q z => eq q (by omega))
  have f : drop v n=pack t := Rec.tail _ _ _
  have g := (afterDelay stock later large low hn u f).2
  rw [Repeat.before,(high hn u f).2,←trace_eq (by omega) (Machine.Fixed.tickSame eq d)] at g
  exact g

theorem translate (stock : Installed pack w r) (later : Placed pack w j k)
    (large : 47*w+22≤12*j) (low : Responds pack w d l a p c)
    (high : Responds pack w d (i+l) a m b) : m=i+p ∧ b=c := by
  obtain ⟨u,e⟩ := Machine.Fixed.launch (i+l) a (pack History.clear)
  have hn : 2≤16+56*(i+l) := by omega
  have f := forwards stock later large low high hn u e
  have g := (afterDelay stock later large low hn u e).1
  exact Machine.Fixed.unique (by omega) (high hn u e).1 (extendRun f g)

theorem limit (stock : Installed pack w r) (later : Placed pack w j k)
    (low : Responds pack w d l a p c) (high : Responds pack w d (i+l) a m b)
    (diff : m≠i+p ∨ b≠c) : 12*j<47*w+22 := by
  apply Nat.lt_of_not_ge
  intro large
  obtain ⟨u,v⟩ := translate stock later large low high
  exact diff.elim (fun h => h u) (fun h => h v)

end Field.Lift.Window
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
