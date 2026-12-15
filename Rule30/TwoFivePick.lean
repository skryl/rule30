import Rule30.TwoFiveDevice

/-!
A paired subtraction scan. The PC selects one bank and the borrow
acts on that bank alone. Each literal comes from one raw site, each
result appears in the same two raw locations. The selection bit flips
every four packet turns, so adjacent turns address X then Y.
-/
namespace Rule30.Two.Feedback.Five.Pick
open Recurrent Control Rule30.Packet Routing Routing.Op
open Rule30.Plan.Packed (join pack pack_bit pack_lt)
set_option Elab.async false

def code (b : Bool) := if b then 176705 else 438849
def codes (b : Bool) := [code b,140453,145803,140453]
def response (b : Bool) (s : State) : State :=
  if b then [2,4,0,0,0][s.val]! else [2,4,0,1,1][s.val]!

private def plans (b : Bool) (s : State) : Dense.Steps :=
  [[(10,"33313"),(11,"13333"),(13,"13333"),(14,"13333")],
   [(10,"13333"),(11,"33313"),(9,"13333"),(9,"13333")],
   [(9,"13333"),(8,"13333"),(8,"33313"),(10,"31333")],
   [(6,"13333"),(6,"13333"),(8,"31333"),(10,"33313")],
   [(11,"31333"),(11,"13333"),(12,"13333"),(11,"13333")],
   [(8,"13333"),(8,"13333"),(10,"31333"),(13,"31333")],
   [(8,"13333"),(7,"13333"),(9,"31333"),(9,"13333")],
   [(7,"13333"),(8,"13333"),(8,"33313"),(10,"31333")],
   [(9,"13333"),(8,"13333"),(8,"33313"),(10,"31333")],
   [(12,"31333"),(12,"13333"),(11,"33331"),(10,"13333")]][5*b.toNat+s.val]!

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

private def short : Op := ⟨13,18,176705,10⟩

private theorem protect : short.Safe := by constructor <;> decide +kernel

private theorem valid (b : Bool) : (Dense.cmd (code b)).Safe := by
  have h := safe b
  rw [codes,List.all_cons,Bool.and_eq_true] at h
  exact Dense.shielded h.1

private def front (r : Row) : Row := fun i => r (i-1)

private theorem shifted (r : Row) (j : Int) (b : Bool) :
    short.turn (front r) j=(Dense.cmd (code b)).turn r j := by
  change run (fun i => r (i-1)) 13 (j+13-18)=run r 13 (j+13-19)
  rw [translate,show j+13-18-1=j+13-19 by omega]

theorem wire {x y : Row} {b : Bool} (h : LeftEq x (Dense.load (codes b) y)) :
    x (-1)=(!b) ∧ LeftEq (toggle x (-1)) (Dense.load (codes (!b)) y) := by
  let t := Dense.load [140453,145803,140453] y
  have h' : LeftEq x ((Dense.cmd (code b)).load t) := h
  obtain ⟨p,k⟩ := readied (valid b) h'
  have data : Has x (-19) 19 (code b) := p
  refine ⟨(data 18 (by decide)).symm.trans (by cases b <;> rfl),?_⟩
  have f : short.Present (front x) := by
    intro i hi
    change i<18 at hi
    change (176705:Nat).testBit i=x (-18+i-1)
    rw [show (-18:Int)+i-1= -19+i by omega]
    exact (Has.replace data (m:=18) (b:=176705) (by decide)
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

def label (q b : Bool) : State := if q then if b then 4 else 2 else if b then 1 else 0
def chain (d q b : Bool) := b && !(q && d)
def raw (d q b : Bool) := join 1 19 (code d) (packet (label q b))

theorem read (q b : Bool) :
    (packet (label q b)).testBit 4=q ∧ (packet (label q b)).testBit 7=b :=
  by decide +revert +kernel

theorem action (d q b : Bool) :
    (gate d).action (label q b)=label (!q) (chain d q b) := by decide +revert +kernel

private theorem signed (d q b : Bool) :
    (evolve (raw d q b) 3).testBit 18=(d ^^ (q && b)) ∧
    (evolve (raw d q b) 4).testBit 16=(d ^^ (q && b)) := by decide +revert +kernel

theorem digit {x y : Row} {d q b : Bool} (h : (gate d).Live x y (label q b)) :
    x (-1)=(!d) ∧ run x 3 2=(d ^^ (q && b)) ∧ run x 4 1=(d ^^ (q && b)) := by
  have l : Has x (-19) 19 (code d) :=
    (Routing.Op.readied (valid d)
      (y:=Dense.load [140453,145803,140453] y) h.base).1
  have r : Has x (-19) 27 (raw d q b) := l.append h.data
  exact ⟨(wire (b:=d) h.base).1,
    (r.after (m:=19) 3 (by decide) 18 (by decide)).symm.trans (signed d q b).1,
    (r.after (m:=17) 4 (by decide) 16 (by decide)).symm.trans (signed d q b).2⟩

theorem registers {x y : Row} {q b : Bool} (h : Held x y (label q b)) :
    x 4=q ∧ x 7=b :=
  ⟨(h.data 4 (by decide)).symm.trans (read q b).1,
    (h.data 7 (by decide)).symm.trans (read q b).2⟩

end Rule30.Two.Feedback.Five.Pick
