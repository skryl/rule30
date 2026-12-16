import Rule30.QueueVetoFuseTrackPhase

/-! Undo the finite echo return. Right permutivity in the
moving frame carries the xor at the last disagreement. -/
namespace Rule30.QueueVeto.FuseTrack
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Flare (Base same inspect interior)
open Queue.Flare.Mill (slide slideRun)
open Queue.Fast (Clock)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open TrackSignal
open Quick.Seven.Library.Steer.Back (repair restore)
set_option maxRecDepth 8192
set_option Elab.async false
namespace Phase
open Queue.Flare (bit)


variable {x y : Row} {p r a : Int} {t : Nat}

theorem toggle (l : ∀ i>r,x i=y i) (t : Nat) :
    (frame x t r ^^ frame y t r)=(x r ^^ y r) := by
  by_cases h : x r=y r
  · have v : ∀ i≥r,x i=y i := by
      intro i u
      by_cases e : i=r
      · rwa [e]
      exact l i (by omega)
    rw [Ruler.same v t r (Int.le_refl _),h,Bool.xor_self,Bool.xor_self]
  have u := (Ruler.front (show Rightmost x y r from ⟨h,l⟩) t).1
  rw [Bool.eq_not_of_ne u,Bool.eq_not_of_ne h]
  simp

def modify (x : Row) (r : Int) (b : Bool) : Row :=
  fun i => if i=r then x i ^^ b else x i

theorem earlier (h : Base x a p) (l : ∀ i>r,frame y t i=x i)
    {b : Bool} (f : frame y t r=(x r ^^ b)) (e : r<a-31*↑t) :
    y r=(bit (p-71*↑t+(r-(a-31*↑t))) ^^ b) := by
  let z := modify y r b
  have q : ∀ i>r,y i=z i := by intro i u;simp [z,modify,show i≠r by omega]
  have w : frame z t r=x r := by
    have u := toggle q t
    rw [f,show z r=(y r ^^ b) by simp [z,modify]] at u
    have d : ∀ a b c d : Bool,((a ^^ b) ^^ c)=(d ^^ (d ^^ b)) → c=a := by decide
    exact d _ _ _ _ u
  have u : ∀ i>r-1,frame z t i=x i := by
    intro i g
    by_cases m : i=r
    · rwa [m]
    rw [←Ruler.same (a:=r+1) (fun i d => q i (by omega)) t i (by omega)]
    exact l i (by omega)
  have g := Boundary.earlier h u r (by omega) e
  rw [show z r=(y r ^^ b) by simp [z,modify]] at g
  rw [←g,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

variable {c : Clock} {j n : Nat} {v : Word}

theorem absolute (a : c.E+n=age j v) (k : Nat) :
    c.E+(n+West.delay j k)=2^(j+1)*(body v+3+2*k) := by
  rw [←Nat.add_assoc,a,West.delay,←Nat.add_assoc,
    Nat.pow_succ 2 (j+1),Nat.mul_add (2^(j+1)) (body v+3),
    Nat.mul_assoc (2^(j+1)) 2 k,age,Nat.pow_succ,Nat.mul_assoc (2^j) 2 (body v+3),
    show 2*(body v+3)=2*body v+5+1 by omega,Nat.mul_succ (2^j) (2*body v+5)]

theorem returned (a : c.E+n=age j v) (k : Nat) :
    frame (c.row (n+West.delay j k)) (c.P*c.E) (c.tap (j+1))=
      (c.x (c.tap (j+1)) ^^ v.headD true) := by
  rw [←Clock.add,Nat.add_comm _ c.E,absolute a k,←Nat.zero_add (2^(j+1)*_),
    Clock.stride,Clock.zero]
  congr 1
  cases v with
  | nil => simp [body]
  | cons b v => cases b <;> simp [body] <;> omega

end Phase
end Rule30.QueueVeto.FuseTrack
