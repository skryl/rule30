import Rule30.TagRelaySixteenArm
import Rule30.TagRelaySixteenChart
import Rule30.TagRelaySixteenLand

/-! All sixteen guarded Four packets return to the same cells.
The distance can also absorb any finite number of extra westbound
spins. The returned Store is ordinary, with unconstrained eastern
material. A new guarded launch would need additional control. -/
namespace Rule30.TagRelay.Sixteen
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home.Four (Nibble Store shell span digits shiftBy carry)
open Routing.Op (LeftEq)
open Rule30.Packet (Has evolve)
open Fir (view)

def issue (n : Nat) (y : Row) := reader.arm plan west n (supply y)
def Flight (x : Row) (n : Nat) (i : Nibble) (y : Row) :=
  98≤n ∧ LeftEq x (issue n y) ∧ Has x 0 817 (input i)
def trip (n : Nat) (y : Row) (i : Nibble) : Row := fun j =>
  if j<0 then issue n y j else install i j

variable {x y : Row} {i : Nibble} {n : Nat}

theorem flying (n : Nat) (y : Row) (i : Nibble) (l : 98≤n) : Flight (trip n y i) n i y := by
  refine ⟨l,fun _ u => if_pos u,?_⟩
  intro j p
  rw [trip,if_neg (by omega)]
  exact (installed i).2 _ p

theorem common (n : Nat) (y : Row) (i j : Nibble) (k : Int) (h : k<0 ∨ 30≤k) :
    trip n y i k=trip n y j k := by
  unfold trip
  rw [same i j k h]

theorem Flight.prepared (h : Flight x n i y) : Prepared x n i := by
  refine ⟨h.1,?_,h.2.2⟩
  intro j a b
  rw [h.2.1 _ b,issue,Receiver.arm,if_neg (by omega)]

theorem Flight.entry (h : Flight x n i y) : Store x (issue n y) i := by
  refine ⟨h.2.1,?_⟩
  have v := (installed i).packet.word
  intro k l
  have bound := (by decide +kernel : ∀j : Nibble,span j≤30) i
  rw [v k l,←(installed i).2 k (by omega)]
  exact h.2.2 k (by omega)

theorem readerAligned : reader.Align := by unfold Receiver.Align;decide +kernel

theorem Flight.message_at (h : Flight x n i y) :
    LeftEq (view (run x (1959+10*n)) (↑n-415)) (supply y) ∧
    Has (view (run x (1959+10*n)) (↑n-415)) 0 38 (message i) := by
  have b := Receiver.receive h.prepared.sent
    (show LeftEq x (reader.arm plan west n (supply y)) from h.2.1)
    (by change -1133-9*(n:Int)≤0;omega) readerAligned quiet
    (by change 9*delay i≤171;have := range i;omega) (recognized i)
  have e : reader.flight plan n=1959+10*n := by
    change 974+10*n+985=_
    omega
  have f : reader.place plan n=↑n-415 := by
    rw [Receiver.place,e]
    change -1133-9*(n:Int)-↑(1241:Nat)+↑(1959+10*n)=_
    omega
  rwa [f,e] at b

theorem Flight.arrived (h : Flight x n i y) :
    Store (view (run x (2194+10*n)) (↑n-524)) y (arrive i) := by
  have v := h.message_at
  have w := landed v.1 v.2
  have f : view (run (view (run x (1959+10*n)) (↑n-415)) 235) (-109)=
      view (run x (2194+10*n)) (↑n-524) := by
    funext j
    rw [Fir.view_run,←run_add,view,view,view]
    congr 1 <;> omega
  rwa [f] at w

theorem Flight.rotate {k : Nat} (h : Flight x (524+6*k) i (carry k y)) :
    Store (run x (7434+73*k)) y (shiftBy (arrive i) k) := by
  have c := Home.Four.loop (k:=k) (y:=y) h.arrived
  have f : Recurrent.frame (view (run x (2194+10*(524+6*k))) (↑(524+6*k:Nat)-524)) k=
      run x (7434+73*k) := by
    funext j
    rw [Recurrent.frame,Fir.view_run,←run_add,view]
    congr 1 <;> omega
  rwa [f] at c

theorem Flight.returned (h : Flight x 524 i y) : Store (run x 7434) y (arrive i) := by
  have c := h.arrived
  have f : view (run x (2194+10*524)) (↑(524:Nat)-524)=run x 7434 := by
    funext j
    rw [view,show (↑(524:Nat):Int)-524+j=j by omega]
  rwa [f] at c

def Pins (x : Row) (t : Nat) (v : Nibble) :=
  run x t 1=v.val.testBit 3 ∧ run x t 7=v.val.testBit 2 ∧
  run x t 19=v.val.testBit 1 ∧ run x t 26=v.val.testBit 0

theorem read {t : Nat} (s : Store (run x t) y i) : Pins x (t+1) (digits i) := by
  have q : ∀k : Nibble,28≤span k ∧
      (evolve (shell k) 1).testBit 0=(digits k).val.testBit 3 ∧
      (evolve (shell k) 1).testBit 6=(digits k).val.testBit 2 ∧
      (evolve (shell k) 1).testBit 18=(digits k).val.testBit 1 ∧
      (evolve (shell k) 1).testBit 25=(digits k).val.testBit 0 := by decide +kernel
  obtain ⟨a,b,c,d,e⟩ := q i
  have v := s.word.after (m:=26) 1 (by omega)
  rw [←run_add] at v
  exact ⟨(v 0 (by decide)).symm.trans b,(v 6 (by decide)).symm.trans c,
    (v 18 (by decide)).symm.trans d,(v 25 (by decide)).symm.trans e⟩

theorem Flight.fixed (h : Flight x 524 i y) :
    Pins x 1 (digits i) ∧ Pins x 7435 (digits (arrive i)) :=
  ⟨h.prepared.visible,read (t:=7434) h.returned⟩

theorem permutation (i j : Nibble) : digits (arrive i)=digits (arrive j) ↔ i=j :=
  (Home.Four.distinct _ _).trans (arrive_injective _ _)

end Rule30.TagRelay.Sixteen
