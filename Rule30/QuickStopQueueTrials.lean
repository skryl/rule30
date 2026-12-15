import Rule30.QuickStopQueueCut

/-! At the successful generated trial either the writer or
the child independently blocks the stationary alarm when changed.
A separate direct trial has the same veto. -/
namespace Rule30.Quick.Stop.Free.Port.Queue
open Rotor.Front.Pair.Compass.Queue
open Flare.Retry.Anchor.Runway (Tape tape take bits)
open Flare.Retry.Anchor.Duet (Site located)

def child := Tape.single true
def direct := Tape.pair false true
def long := Tape.pair true true

set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

theorem child_denied : Denied (start child) 98 175 := by
  refine denied (k:=9) (n:=49) (r:=21) (ready _) (east _ _)
    (fun j h => (positive child rfl).1.2 j (Nat.lt_trans h (by decide)))
    (by decide) (by decide) ?_
  decide +kernel

theorem direct_denied : Denied (start direct) 6 80 := by
  refine denied (k:=1) (n:=58) (r:=14) (ready _) (east _ _)
    (fun j h => (positive direct rfl).1.2 j (Nat.lt_trans h (by decide)))
    (by decide) (by decide) ?_
  decide +kernel

theorem first_site (s : Tape) : (clock s).tap 1=86 := by
  apply (clock s).locate ((upper s).higher 32) 1
  rw [show (clock s).P=2 from rfl]
  cases s with
  | empty => decide
  | single a => cases a <;> decide
  | pair a b => cases a <;> cases b <;> decide

theorem literal (a b : Bool) :
    start (.single a) 86=a ∧ start (.pair a b) 86=a ∧
    start (.pair a b) (54+↑(Flare.Retry.second a))=b := by
  rw [show (86:Int)=54+↑(32:Nat) by decide,upper,upper,upper]
  cases a <;> cases b <;> decide

theorem generated :
    Site (clock child) 0 0 0 86 ∧
    Site (clock child) 49 3 98 176 ∧
    (current child 1).tape=[true] ∧
    (clock child).parse ((clock child).row 49) 3 [true]=true := by
  let c := clock child
  have h : c.E+49=Rotor.Front.Pair.Compass.Queue.launch 3 [true] := rfl
  have g : c.tap 4=78 :=
    c.locate ((upper child).higher 24) 4 (by rw [show c.P=2 from rfl];decide +kernel)
  refine ⟨located (w:=[]) rfl rfl ?_,located (w:=[]) h rfl ?_,rfl,
    (c.parsed h ..).mpr ⟨rfl,rfl⟩⟩
  · rw [show 0+1=1 from rfl,first_site];rfl
  rw [show 3+1=4 from rfl]
  exact congrArg (fun i : Int => i+↑(98:Nat)) g.symm

theorem originals :
    Site (clock direct) 3 3 6 81 ∧ Site (clock long) 385 3 770 848 := by
  have a : (clock direct).E+3=Rotor.Front.Pair.Compass.Queue.launch 3 [true] := rfl
  have b : (clock long).E+385=Rotor.Front.Pair.Compass.Queue.launch 3 [true,true] := rfl
  have v : (clock direct).tap 4=75 :=
    (clock direct).locate ((upper _).higher 21) 4
      (by rw [show (clock direct).P=2 from rfl];decide +kernel)
  have u : (clock long).tap 4=78 :=
    (clock long).locate ((upper _).higher 24) 4
      (by rw [show (clock long).P=2 from rfl];decide +kernel)
  refine ⟨located a rfl ?_,located b rfl ?_⟩
  · rw [show 3+1=4 from rfl,v];rfl
  rw [show 3+1=4 from rfl,u];rfl

private theorem toggle (s r : Tape) (i : Nat)
    (e : load r=load s ^^^ 2^i) :
    Flare.Copy.flip (start s) (1+↑i)=start r := by
  funext j
  by_cases w : j≤0
  · obtain ⟨u,rfl⟩ : ∃ u : Nat,j= -↑u := ⟨(-j).toNat,by omega⟩
    rw [Flare.Copy.flip,if_neg (by omega),(ready _).1,(ready _).1]
  obtain ⟨u,rfl⟩ : ∃ u : Nat,j=1+↑u := ⟨(j-1).toNat,by omega⟩
  rw [Flare.Copy.flip,start,start,seedRow,seedRow,Decade.east,Decade.east,e,
    Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases h : i=u
  · subst i
    rw [if_pos rfl,decide_eq_true rfl,Bool.xor_true]
  rw [if_neg (by omega),decide_eq_false h,Bool.xor_false]

theorem writer : Flare.Copy.flip (start child) 86=start (.single false) :=
  toggle _ _ 85 (by decide)

theorem alternate : Flare.Copy.flip (start long) 78=start (.pair true false) :=
  toggle _ _ 77 (by decide)

theorem writer_denied : Denied (start child) 0 85 := by
  intro t
  rw [Flare.Retry.Anchor.Duet.edit,if_neg (by omega),run,Nat.sub_zero,
    show (1:Int)+↑(85:Nat)=86 by decide,writer]
  have h := negative (.single false) rfl
  exact ⟨h _,h.none (ready _) _⟩

theorem long_unchanged (t : Nat) (l : t≤901) (i : Int) (e : i≤4) :
    Flare.Retry.Anchor.Duet.edit (start long) 770 848 t i=run (start long) t i := by
  rw [Flare.Retry.Anchor.Duet.edit]
  split
  · rfl
  exact local_eq (i:=847) (start long) (d:=770) (by omega) (by omega)

end Rule30.Quick.Stop.Free.Port.Queue
