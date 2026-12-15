import Rule30.TwoFiveDevice

/-!
A single raw bit conditionally merges two disjoint pairs. Labels
3 and 4 remember which of two live program states entered the scan.
Labels 1 and 2 remember that state and that a nonzero digit occurred.
Each digit is consulted once, with four 13-tick packet turns.
-/
namespace Rule30.Two.Feedback.Five.PairLatch
open Recurrent Control Rule30.Packet Routing Routing.Op
open Rule30.Plan.Packed (join pack pack_bit pack_lt)
set_option Elab.async false

def code (b : Bool) := if b then 172902 else 435046
def codes (b : Bool) := [code b,140453,140453,140453]
def response (b : Bool) (s : State) : State :=
  if b then [3,1,2,1,2][s.val]! else [2,1,2,3,4][s.val]!

private def plans (b : Bool) (s : State) : Dense.Steps :=
  [[(8,"33313"),(7,"13333"),(6,"31333"),(9,"31333")],
   [(10,"13333"),(11,"33331"),(11,"33313"),(10,"13333")],
   [(10,"13333"),(10,"13333"),(10,"33313"),(12,"13333")],
   [(9,"13333"),(10,"33313"),(12,"13333"),(12,"33133")],
   [(9,"31333"),(9,"13333"),(8,"13333"),(8,"13333")],
   [(7,"33331"),(6,"13333"),(9,"31333"),(8,"13333")],
   [],
   [(9,"13333"),(10,"31333"),(11,"13333"),(12,"13333")],
   [(8,"33313"),(8,"13333"),(10,"31333"),(10,"33313")],
   [(11,"31333"),(14,"31333"),(16,"31333"),(17,"31333")]][5*b.toNat+s.val]!

private def extra (i : Fin 4) : Dense.Steps :=
  [[(8,"13333"),(9,"31333"),(10,"13333"),(10,"33313")],
   [(9,"1131133"),(9,"13333"),(10,"13333"),(10,"33313")],
   [(13,"31333"),(14,"13333"),(16,"31333"),(15,"13333")],
   [(11,"33331"),(12,"31333"),(10,"13333"),(10,"33313")]][i.val]!

theorem safe (b : Bool) : (codes b).all Dense.safe=true := by decide +revert +kernel

set_option maxHeartbeats 3000000 in
private theorem checked (b : Bool) (s : State) :
    ¬(b=true ∧ s=1) →
    Five.check (response b s) (codes b) (plans b s) 8 (packet s)=true := by
  decide +revert +kernel

private theorem more (i : Fin 4) :
    Five.check 1 (codes true) (extra i) 10 (join 1 8 (packet 1) i.val)=true := by
  decide +revert +kernel

def gate (b : Bool) : Device where
  tape := codes b
  action := response b
  safe := safe b
  run := by
    intro x y s h
    by_cases u : b=true ∧ s=1
    · obtain ⟨rfl,rfl⟩ := u
      let i : Fin 4 := ⟨pack (fun i => x (8+i)) 2,pack_lt _ _⟩
      have v : Has x (0+↑(8:Nat)) 2 i.val := by
        intro j hj
        simp [i,pack_bit,hj]
      exact Five.run_all (qs:=codes true) (ps:=extra i) (s:=1)
        (safe _) h.base (h.data.append v) (more i)
    exact Five.run_all (qs:=codes b) (ps:=plans b s) (s:=response b s)
      (safe b) h.base h.data (checked b s u)

private def short : Op := ⟨13,18,172902,10⟩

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
  let t := Dense.load [140453,140453,140453] y
  have h' : LeftEq x ((Dense.cmd (code b)).load t) := h
  obtain ⟨p,k⟩ := readied (valid b) h'
  have data : Has x (-19) 19 (code b) := p
  refine ⟨(data 18 (by decide)).symm.trans (by cases b <;> rfl),?_⟩
  have f : short.Present (front x) := by
    intro i hi
    change i<18 at hi
    change (172902:Nat).testBit i=x (-18+i-1)
    rw [show (-18:Int)+i-1= -19+i by omega]
    exact (Has.replace data (m:=18) (b:=172902) (by decide)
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

end Rule30.Two.Feedback.Five.PairLatch
