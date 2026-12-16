import Rule30.ForwardLoomBraidFeed

/-! Certify each physical gate individually. Besides the main gate at
111, there are four working COPY gates. The proof includes the edited
branch and checks all 31 cells, not only the observed data bit. -/
namespace Rule30.ForwardLoom.Braid.Intake
open Seam Watched.Control

def pairs (j : Nat) := routePlan.take (6*j)
def atSite (j : Nat) : Int := 101-10*↑j
def copies (d : Bool) (j : Nat) := Rejoin.sweep (pairs j) (panel d)
def hold (d : Bool) : Shelf.Record := ⟨12,d,false,false⟩

theorem appended (u v : Rejoin.Plan) (p : Rail) :
    Rejoin.control (u++v) p=Rejoin.control u (Rejoin.control v p) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨c,b⟩ := a
    rw [List.cons_append,Rejoin.control,Rejoin.control,ih]

set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

theorem stage : ∀d : Bool,∀j : Fin 4,
    Rejoin.fits (pairs j.val) (panel d)=true ∧
    109-10*j.val≤reach (pairs j.val) (panel d) 109 ∧
    ∀k : Fin 31,(copies d j.val).testBit (78-10*j.val+k.val)=
      (hold d).image (↑k.val-22) := by decide +kernel

variable {X : Row} {f : Key} {a b d : Bool} {w : Word}

theorem Prepared.gate (h : Prepared X f a b w) : Shelf.Slot X 111 ⟨f,a,b,false⟩ := by
  have m : ∀op : Key,∀x y : Bool,∀k : Fin 31,
      (Intake.start op x y).testBit (88+k.val)=
        (Shelf.Record.mk op x y false).image (↑k.val-22) := by decide +kernel
  apply Shelf.Slot.load
  intro i l u
  obtain ⟨k,rfl⟩ : ∃k : Nat,i=89+↑k := ⟨(i-89).toNat,by omega⟩
  rw [h _ (by omega),seed,show (89:Int)+↑k=1+↑(88+k:Nat) by omega,right,
    show (1:Int)+↑(88+k:Nat)-111=↑k-22 by omega]
  exact m f a b ⟨k,by omega⟩

theorem Ready.copy (h : Ready X d w) (j : Nat) (u : j<4) :
    Shelf.Slot (run X (12*j)) (atSite j) (hold d) := by
  obtain ⟨v,g,z⟩ := stage d ⟨j,u⟩
  simp only at v g z
  let p := Rejoin.control (routePlan.drop (6*j)) (tape (script w))
  have e : LeftOf X (Rejoin.visit (pairs j) p (panel d)) 109 := by
    rw [Rejoin.visit,pairs,show p=Rejoin.control _ _ from rfl,←appended,List.take_append_drop]
    exact h
  have r := (watch (n:=109) e v (by omega)).1
  rw [show (pairs j).length=6*j by rw [pairs,List.length_take,routeSize];omega,
    show 2*(6*j)=12*j by omega] at r
  apply Shelf.Slot.load
  intro i l q
  unfold atSite at *
  obtain ⟨k,rfl⟩ : ∃k : Nat,i=79-10*↑j+↑k := ⟨(i-79+10*↑j).toNat,by omega⟩
  rw [r _ (by omega),show (79:Int)-10*↑j+↑k=1+↑(78-10*j+k:Nat) by omega,right,
    show (1:Int)+↑(78-10*j+k:Nat)-(101-10*↑j)=↑k-22 by omega]
  exact z ⟨k,by omega⟩

theorem Ready.latch (h : Ready X d w) (j : Nat) (u : j<4) :
    run X (12*(j+1)) (99-10*↑j)=d := by
  have r := (h.copy j u).read.2.2.1
  rw [←run_add,atSite,show (101:Int)-10*↑j-2=99-10*↑j by omega] at r
  rw [Nat.mul_succ,r]
  cases d <;> decide

end Rule30.ForwardLoom.Braid.Intake
