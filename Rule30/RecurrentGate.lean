import Rule30.RecurrentGround

/-!
A recurrent nonlinear feedback register in Rule 30. A fresh legal
state is available every 13 ticks. Three adjacent raw bits pass
through every three-bit word once in each eight visits.
-/
namespace Rule30.Recurrent
open Rule30.Packet Plan.Packed Routing Routing.Op Stride

abbrev Phase := Fin 8

def word (s : Phase) : Nat :=
  [0xa5a8c2404ef988f2d24cdcee6,0x6efe29f97e5c39587d746dae6,
   0x203fed020e7922ebad24cdcee6,0x2356a4a6b0966e3ac7d746dae6,
   0xfbadfc004ef988f2d24cdcee6,0x33118f3e97e5c39587d746dae6,
   0xcf5035e0e7922ebad24cdcee6,0x1d2013ccb0966e3ac7d746dae6][s.val]!

def plan (s : Phase) : List Bool :=
  parse ["13333","33331","33331","33331","33313","33331","33313","33313"][s.val]!

structure Ready (x : Row) (s : Phase) : Prop where
  base : LeftEq x ground
  data : Has x 0 102 (word s)

def tape (a : Nat) := join 1 19 280326 a

theorem transfer {x : Row} {a b n m : Nat} {ds : List Bool}
    (h : LeftEq x ground) (p : Has x 0 n a) (time : elapsed ds = 13)
    (check : checkSteps b m (19+n) (tape a) ds = true) :
    Has (turn x) 0 m b := by
  have cmd : Has x (-19) 19 280326 := present.other h
  have full := cmd.append p
  have e := sound full check
  rw [time] at e
  intro i hi
  rw [e i hi,turn]
  congr 1
  omega

private theorem ok (s : Phase) :
    elapsed (plan s) = 13 ∧
    checkSteps (word (s+1)) 102 121 (tape (word s)) (plan s) = true := by
  decide +revert +kernel

variable {x : Row} {s : Phase}

theorem Ready.step (h : Ready x s) : Ready (turn x) (s+1) :=
  ⟨left h.base, transfer h.base h.data (ok s).1 (ok s).2⟩

abbrev Triple := Bool × Bool × Bool

def values (s : Phase) : Triple :=
  [(true,true,false),(true,true,true),(true,false,true),(false,false,true),
   (false,false,false),(false,true,true),(true,false,false),(false,true,false)][s.val]!

def update (q : Triple) : Triple :=
  let (a,b,c) := q
  (b,!c,!(a ^^ (b || c)))

theorem feedback (s : Phase) : values (s+1) = update (values s) := by decide +revert +kernel

theorem covers (a b c : Bool) : ∃ s : Phase, values s = (a,b,c) := by
  refine ⟨if a then if b then if c then 1 else 0 else if c then 2 else 6
    else if b then if c then 5 else 7 else if c then 3 else 4, ?_⟩
  decide +revert +kernel

def read (x : Row) (j : Int) : Triple := (x j,x (j+1),x (j+2))

private theorem seen (s : Phase) :
    let x := evolve (word s) 3
    (x.testBit 68,x.testBit 69,x.testBit 70) = values s := by decide +revert +kernel

theorem Ready.read (h : Ready x s) : Recurrent.read (run x 3) 71 = values s := by
  have e := h.data.after (m:=96) 3 (by decide)
  have ok := seen s
  dsimp only at ok
  rw [e 68 (by decide),e 69 (by decide),e 70 (by decide)] at ok
  exact ok

end Rule30.Recurrent
