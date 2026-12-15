import Rule30.TwoFiveDevice

/-!
Two consecutive subtractions from one operand. The first write
is the actual left input of the next Rule 30 update. The two
borrows then travel to the next digit in the same packet.
-/
namespace Rule30.Two.Feedback.Five.Tandem
open Recurrent Control Rule30.Packet Routing Routing.Op
open Rule30.Plan.Packed (join pack pack_bit pack_lt)
set_option Elab.async false

def code (d : Bool) := if d then 426290 else 164146
def final := [140453,140453,161768,140453]
def codes (d : Bool) := code d :: final
def response (d : Bool) (s : State) : State :=
  if d then [3,4,3,3,3][s.val]! else [0,0,4,3,4][s.val]!

private def plans (b : Bool) (s : State) : Dense.Steps :=
  [[(9,"13333"),(10,"13333"),(10,"33313"),(12,"13333"),(14,"13333")],
   [(7,"13333"),(8,"33313"),(10,"33313"),(12,"13333"),(14,"13333")],
   [(9,"13333"),(8,"13333"),(8,"13333"),(11,"31333"),(12,"31333")],
   [(8,"13333"),(9,"13333"),(10,"13333"),(7,"13333"),(8,"13333")],
   [(12,"31333"),(8,"13333"),(8,"13333"),(11,"31333"),(12,"31333")],
   [(11,"33313"),(10,"13333"),(8,"13333"),(8,"13333"),(8,"33133")],
   [(9,"13333"),(8,"13333"),(8,"13333"),(11,"31333"),(12,"31333")],
   [(10,"13333"),(12,"13333"),(13,"13333"),(16,"33133"),(17,"13333")],
   [(8,"13333"),(7,"13333"),(8,"13333"),(8,"13333"),(8,"33133")],
   [(11,"31333"),(14,"13333"),(12,"13333"),(11,"31333"),(11,"13333")]][5*b.toNat+s.val]!

theorem safe (b : Bool) : (codes b).all Dense.safe=true := by decide +revert +kernel

set_option maxHeartbeats 3000000 in
private theorem checked (b : Bool) (s : State) :
    Five.check (response b s) (codes b) (plans b s) 8 (packet s)=true := by
  decide +revert +kernel

def gate (b : Bool) : Device where
  tape := codes b
  action := response b
  safe := safe b
  run := by
    intro x y s h
    exact Five.run_all (qs:=codes b) (ps:=plans b s) (s:=response b s)
      (safe b) h.base h.data (checked b s)

private def short : Op := ⟨13,18,164146,10⟩

private theorem protect : short.Safe := by constructor <;> decide +kernel

theorem valid (b : Bool) : (Dense.cmd (code b)).Safe := by
  have h := safe b
  rw [codes,List.all_cons,Bool.and_eq_true] at h
  exact Dense.shielded h.1

private def front (r : Row) : Row := fun i => r (i-1)

private theorem shifted (r : Row) (j : Int) (b : Bool) :
    short.turn (front r) j=(Dense.cmd (code b)).turn r j := by
  change run (fun i => r (i-1)) 13 (j+13-18)=run r 13 (j+13-19)
  rw [translate,show j+13-18-1=j+13-19 by omega]

theorem wire {x y : Row} {b : Bool} (h : LeftEq x (Dense.load (codes b) y)) :
    x (-1)=b ∧ LeftEq (toggle x (-1)) (Dense.load (codes (!b)) y) := by
  let t := Dense.load [140453,140453,161768,140453] y
  have h' : LeftEq x ((Dense.cmd (code b)).load t) := h
  obtain ⟨p,k⟩ := readied (valid b) h'
  have data : Has x (-19) 19 (code b) := p
  refine ⟨(data 18 (by decide)).symm.trans (by cases b <;> rfl),?_⟩
  have f : short.Present (front x) := by
    intro i hi
    change i<18 at hi
    change (164146:Nat).testBit i=x (-18+i-1)
    rw [show (-18:Int)+i-1= -19+i by omega]
    exact (Has.replace data (m:=18) (b:=164146) (by decide)
      (by cases b <;> decide) i hi)
  have e : LeftEq (front x) (front (toggle x (-1))) := by
    intro i hi
    rw [front,front,toggle,if_neg (by omega)]
  have z : (Dense.cmd (code (!b))).Present (toggle x (-1)) := by
    have m := changed data 18
    rw [show (-19 : Int)+↑(18:Nat)= -1 by decide,
      show code b ^^^ (1 <<< 18)=code (!b) by cases b <;> decide] at m
    exact m
  have r := ready (valid (!b)) t
  intro i hi
  apply recover (valid (!b)) (n:=(-i).toNat) z r.1 _ i (by omega) hi
  intro j _ hj
  have v := shield protect f e j hj
  rw [shifted x j b,shifted _ j (!b),k j hj] at v
  exact v.symm.trans (r.2 j hj).symm

def label (b c : Bool) : State := if b then if c then 1 else 0 else if c then 4 else 3
def take (d b : Bool) := b && !d
def raw (d b c : Bool) := join 1 19 (code d) (packet (label b c))

theorem read (b c : Bool) :
    (packet (label b c)).testBit 3=b ∧ (packet (label b c)).testBit 7=c :=
  by decide +revert +kernel

theorem action (d b c : Bool) :
    (gate d).action (label b c)=label (take d b) (take (d ^^ b) c) :=
  by decide +revert +kernel

private theorem signed (d b c : Bool) :
    (evolve (raw d b c) 3).testBit 18=(d ^^ b) ∧
    (evolve (raw d b c) 3).testBit 19=false ∧
    (evolve (raw d b c) 3).testBit 20=c := by decide +revert +kernel

variable {x y : Row} {d b c : Bool}

theorem word (h : (gate d).Live x y (label b c)) : Has x (-19) 27 (raw d b c) := by
  have l : Has x (-19) 19 (code d) :=
    (Routing.Op.readied (valid d) (y:=Dense.load final y) h.base).1
  exact l.append h.data

theorem digit (h : (gate d).Live x y (label b c)) :
    x (-1)=d ∧ run x 3 2=(d ^^ b) ∧ run x 3 3=false ∧ run x 3 4=c ∧
    run x 4 3=(run x 3 2 ^^ c) := by
  have r := (word h).after (m:=21) 3 (by decide)
  have e : run x 3 3=false := (r 19 (by decide)).symm.trans (signed d b c).2.1
  have f : run x 3 4=c := (r 20 (by decide)).symm.trans (signed d b c).2.2
  refine ⟨(wire (b:=d) h.base).1,
    (r 18 (by decide)).symm.trans (signed d b c).1,e,f,?_⟩
  change (run x 3 2 ^^ (run x 3 3 || run x 3 4))=_
  rw [e,f,Bool.false_or]

theorem registers (h : Held x y (label b c)) : x 3=b ∧ x 7=c :=
  ⟨(h.data 3 (by decide)).symm.trans (read b c).1,
    (h.data 7 (by decide)).symm.trans (read b c).2⟩

end Rule30.Two.Feedback.Five.Tandem
