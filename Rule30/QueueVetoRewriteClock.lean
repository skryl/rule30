import Rule30.QueueVetoRewriteBoard

/-! The moving tap is unchanged by the parity compensation.
At the selected launch the detached ray lands exactly at site 31. -/
namespace Rule30.QueueVeto.Rewrite
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

private theorem transfer {x y : Row} {a : Int} {t : Nat}
    (h : Rightmost (frame x t) x a) (e : ∀ i>a, y i=x i) :
    Rightmost (frame y t) y a := by
  constructor
  · by_cases l : y a=x a
    · have s : ∀ i≥a, y i=x i := by
        intro i g
        by_cases q : i=a
        · rw [q];exact l
        exact e _ (by omega)
      rw [Ruler.same s _ _ (by omega),l]
      exact h.1
    have u := (Ruler.front (show Rightmost y x a from ⟨l,e⟩) t).1
    exact (show ∀ i j k m : Bool,i≠j → j≠k → m≠k → i≠m by decide) _ _ _ _ u h.1 l
  intro i l
  rw [Ruler.same (a:=a+1) (fun j hj => e j (by omega)) _ _ (by omega),h.2 _ l,e _ l]

theorem ahead {x : Row} (t s : Nat) :
    run (frame x t) s=frame (run x s) t := by
  funext i
  have z := congrFun (Ruler.add x t s) (i-↑s)
  rw [frame,frame,Int.sub_add_cancel,Int.natCast_add,
    show i-↑s+(↑t+↑s)=i+↑t by omega,Nat.add_comm t s,run_add] at z
  exact z.symm



variable (n : Nat) (b : Bool)

def sender : Clock where
  x := start n b
  d := roof n
  P := 2
  E := age 0 (input b n)
  B j := Copper.locate (start n b) (roof n) (west n) (2*2^j)
  H := fun i l => (header n b).returns (k:=0) (by decide +kernel) i (by omega)
  L j := Copper.found (left n b) (by
    have := enough n
    have := sum n
    unfold west roof
    omega) (changes j)

theorem senderRow : (sender n b).x=start n b := by simp only [sender]
theorem senderTop : (sender n b).d=roof n := by simp only [sender]

theorem reference :
    Rightmost (frame (guide n) (stride n)) (guide n) (ref.tap (rank n)) := by
  have a : Rightmost (frame anchor (stride n)) anchor (ref.tap (rank n)) :=
    ref.change (rank n)
  have m := Ruler.front a (parity n)
  rw [←Ruler.add,Nat.add_comm,Ruler.add] at m
  exact m

theorem tap : (sender n b).tap (rank n)=ray n := by
  have d := transfer (reference n) (atEntry n b)
  have f := ((sender n b).change (rank n)).after (entry n)
  rw [Clock.row,show (sender n b).P=2 from rfl,ahead,senderRow,←show stride n=2*2^rank n from rfl] at f
  have a := f.unique d
  rw [position] at a
  omega

theorem raw :
    (sender n b).tap (rank n)+↑(date n)=31 ∧
    (sender n b).row (ticks n) ((sender n b).tap (rank n))=b := by
  rw [tap,Clock.row,show (sender n b).P=2 from rfl,frame,ray,
    show 2*ticks n=date n from rfl,Int.sub_add_cancel]
  rw [senderRow,restored,polarity]
  simp

theorem loaded : Queue.Binary.Loaded (sender n b) program := by
  have a : (List.ofFn fun i : Fin (Queue.Fast.raw program).length =>
      (5:Nat).testBit i.val)=Queue.Fast.raw program := by decide +kernel
  apply Eq.trans _ a
  unfold Queue.Binary.table
  apply congrArg List.ofFn
  funext i
  simp only [senderRow,senderTop]
  exact header n b i.val

theorem advance (i : Nat) (h : live program (input b n) (i+1)) :
    let c := sender n b
    let u := time b n i
    let s := current b n i
    Queue.Binary.State c s u ∧ Queue.Binary.parse c 6 (c.row u) i s.tape=true ∧
    ∃ j,0<j ∧ (∀ d,Queue.Binary.Move c [3,3] (c.row u) d ↔ d=j) ∧
      u+j=time b n (i+1) ∧ Queue.Binary.State c (CTS.next s) (u+j) :=
  Queue.Binary.move (loaded n b) rfl h

end Rule30.QueueVeto.Rewrite
