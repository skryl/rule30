import Rule30.TwoFiveReceiver
import Rule30.TwoMachine

/-!
A binary digit on a common representation. The same 10 bits work
for increment, hold and decrement. Every five ticks a six-bit signed
carry returns ten rays farther west.
-/
namespace Rule30.Two.SignedRelay
open Routing Routing.Op Packet Plan.Packed

inductive Move where
  | down
  | stay
  | up
  deriving DecidableEq, Repr

def Move.code : Move → Nat
  | .down => 22
  | .stay => 12
  | .up => 44

def Move.write (m : Move) (d : Bool) := if m=.stay then d else !d
def Move.carry (m : Move) (d : Bool) :=
  match m with
  | .down => if d then Move.stay else Move.down
  | .stay => Move.stay
  | .up => if d then Move.up else Move.stay

def Signal (x : Row) (m : Move) := Has x 0 6 m.code
def digit (d : Bool) : Op := ⟨5,10,182+512*d.toNat,5⟩
def load (d : Bool) (y : Row) := (digit d).load y
def read (x : Row) := x (-1)
def written (x : Row) := run x 4 3
def next (x : Row) : Row := fun i => run x 5 (i-5)

theorem safe (d : Bool) : (digit d).Safe := by constructor <;> decide +revert +kernel

private theorem check (m : Move) (d : Bool) :
    ∀ v : Fin (2^(digit d).reach),
      (digit d).gate 6 m.code (m.carry d).code v.val=true := by
  cases m <;> decide +revert +kernel

private theorem updateTest (m : Move) (d : Bool) (v : Fin 4) :
    (evolve (join 1 1 d.toNat (join 1 6 m.code v.val)) 4).testBit 0=m.write d := by
  cases m <;> decide +revert +kernel

variable {d : Bool} {m : Move} {x y : Row}

theorem Signal.test (p : Signal x m) : x 1=decide (m=.down) := by
  exact (p 1 (by decide)).symm.trans (by cases m <;> rfl)

theorem Signal.update (p : Signal x m) : written x=m.write (read x) := by
  have a : Has x (-1) 1 (read x).toNat := by
    intro i hi
    rw [show i=0 by omega,read]
    change (x (-1)).toNat.testBit 0=x (-1)
    cases x (-1) <;> rfl
  let v : Fin 4 := ⟨pack (fun i => x (6+i)) 2,pack_lt _ _⟩
  have b : Has x 6 2 v.val := by intro i hi;simp [v,pack_bit,hi]
  have r := (a.append (Has.append p b)).after (m:=1) 4 (by decide)
  exact (r 0 (by decide)).symm.trans (updateTest m (read x) v)

theorem advance (h : LeftEq x (load d y)) (p : Signal x m) :
    read x=d ∧ written x=m.write d ∧ LeftEq (next x) y ∧ Signal (next x) (m.carry d) := by
  obtain ⟨a,b⟩ := readied (safe d) h
  have f : read x=d :=
    (a 9 (by change 9<10;decide)).symm.trans (by cases d <;> rfl)
  have g : (digit d).turn x=next x := by
    funext i
    change run x 5 (i+5-10)=run x 5 (i-5)
    congr 1;omega
  have t := act (safe d) a (show Has x 0 6 m.code from p) (check m d)
  rw [g] at b t
  exact ⟨f,by rw [p.update,f],b,t⟩

private def low : Op := ⟨5,9,182,5⟩
private def view (x : Row) : Row := fun i => x (i-1)

private theorem protect : low.Safe := by constructor <;> decide +kernel

private theorem changeView (r : Row) (d : Bool) (i : Int) :
    low.turn (view r) i=(digit d).turn r i := by
  change run (fun j => r (j-1)) 5 (i+5-9)=run r 5 (i+5-10)
  rw [Recurrent.translate,show i+5-9-1=i+5-10 by omega]

/-- The operand can be edited at its opening by changing one site
alone. Its control packet and all waiting digits stay identical. -/
theorem reverse (h : LeftEq x (load d y)) (p : Signal x m) :
    LeftEq (Recurrent.toggle x (-1)) (load (!d) y) ∧
    Signal (Recurrent.toggle x (-1)) m := by
  obtain ⟨a,b⟩ := readied (safe d) h
  have c : Has x (-10) 10 (182+512*d.toNat) := a
  have f : low.Present (view x) := by
    intro i hi
    change i<9 at hi
    change (182:Nat).testBit i=x (-9+i-1)
    rw [show (-9:Int)+i-1= -10+i by omega]
    exact (c.replace (m:=9) (by decide) (by cases d <;> decide) (b:=182)) _ hi
  have e : LeftEq (view x) (view (Recurrent.toggle x (-1))) := by
    intro i hi
    rw [view,view,Recurrent.toggle,if_neg (by omega)]
  have z : (digit (!d)).Present (Recurrent.toggle x (-1)) := by
    have r := Recurrent.changed c 9
    rw [show (-10:Int)+↑(9:Nat)= -1 by decide,
      show (182+512*d.toNat) ^^^ (1 <<< 9)=182+512*(!d).toNat by cases d <;> decide] at r
    exact r
  refine ⟨?_,?_⟩
  · intro i hi
    have r := ready (safe (!d)) y
    apply recover (safe (!d)) (n:=(-i).toNat) z r.1 _ i (by omega) hi
    intro j _ hj
    have u := shield protect f e j hj
    rw [changeView x d,changeView _ (!d),b j hj] at u
    exact u.symm.trans (r.2 j hj).symm
  intro i hi
  rw [Recurrent.toggle,if_neg (by omega),p _ hi]

end Rule30.Two.SignedRelay
