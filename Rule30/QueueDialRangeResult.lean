import Rule30.QueueDialRangeDates

/-!
Both clocks have the same strobe period within a pair. The long
input is live through every step. At the positive launch date the
long raw parse is a zero, and its actual launch is later. All
positive branches in a plan reach one common physical contact row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Range
open Compass.Pulse (Word)
open Train (input atStep)

variable (p : Plan) (xs : Word) (f : Fits p xs)

theorem continued (i : Nat) :
    let c := clock p xs false f
    let t := Binary.elapsed program (input xs false) i
    let s := Train.atStep xs false i
    Binary.State c s t ∧ Binary.parse c 2 (c.row t) i s.tape=true ∧
      ∃k,0<k ∧ Binary.Move c [2,0] (c.row t) k := by
  obtain ⟨a,b,k,h,m,_⟩ := advance p xs false f i (fun i _ => (Train.forever xs i).1)
  exact ⟨a,b,k,h,(m _).mpr rfl⟩

theorem late :
    let c := clock p xs false f
    let k := Train.count xs
    let n := Train.epoch xs
    let s := false::true::Train.pairs (Train.ones xs)
    c.P*n=wait p xs ∧ n<Binary.elapsed program (input xs false) k ∧
    Binary.parse c 2 (c.row n) k s=true ∧ ¬Binary.Mark c [2,0] 1 (c.row n) := by
  let c := clock p xs false f
  let s := false::true::Train.pairs (Train.ones xs)
  have e : c.E+Train.epoch xs=Binary.age (Train.count xs) s := Train.negativeAge xs
  have b := (Binary.reaches (c:=c) (p:=program) (w:=input xs false)
    (k:=Train.count xs) rfl (fun i _ => (Train.forever xs i).1)).2.2
  change (Train.atStep xs false (Train.count xs)).tape.length ≤
    Binary.capacity c 2 (Train.count xs) at b
  rw [Train.head] at b
  have a : s.length≤Binary.capacity c 2 (Train.count xs) := by
    change (false::true::false::Train.pairs (Train.ones xs)).length≤_ at b
    unfold s
    simp only [List.length_cons] at b ⊢
    omega
  refine ⟨rfl,Train.laterMiss xs,(Binary.parsed c e a ..).mpr ⟨rfl,rfl⟩,?_⟩
  rintro ⟨k,w,_,g⟩
  have y := ((Binary.parsed c e a k _).mp g).2
  exact Bool.false_ne_true (List.cons.inj y).1.symm

include f

theorem common (ys : Word) (g : Fits p ys) (v : Bool) (s : Nat) :
    run (start p xs v) (wait p xs+s)=run (start p ys v) (wait p ys+s) := by
  rw [run_add,run_add,meeting p xs v f,meeting p ys v g]

theorem different (ys : Word) (g : Fits p ys) (h : xs ≠ ys) :
    start p xs true ≠ start p ys true := by
  intro e
  have a := yes p xs f
  have b := yes p ys g
  rw [e] at a
  rcases Nat.lt_trichotomy (soundAt p xs) (soundAt p ys) with q|q|q
  · exact b.2 _ q a.1
  · exact (uniqueDates f g h).2 q
  exact a.2 _ q b.1

theorem physical (v : Bool) :
    let c := clock p xs v f
    (encoding p).row (input xs v)=c.x ∧
    Binary.Loaded c program ∧ c.tap (Train.count xs+1)+↑(wait p xs)=markSite p ∧
    run c.x (wait p xs) (markSite p)=v ∧
    (Crossing.read c.x ↔ Halts CTS.next CTS.halted (Train.source xs v)) :=
  ⟨placed p xs v f,loaded p xs v f,address p xs v f,bit p xs v f,(event p xs v f).1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Range
