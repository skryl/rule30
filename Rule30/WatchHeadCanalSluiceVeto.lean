import Rule30.WatchHeadCanalSluiceClock

/-! The first marked head is causally necessary. The bit is the
only effective input from the entire eastern half of the row at
the actual launch and throughout its flight to the release pin. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sluice
open Compass.Pulse (Word)
open ForwardLoom.Scale (detector)

variable (xs : Word) (c : Bool)

theorem common (i : Int) (e : i<mouth xs) : sample xs true i=sample xs false i :=
  (waiting xs true i e).trans (waiting xs false i e).symm

theorem only {x : Row} (a : ∀i<mouth xs,x i=sample xs c i) (u : Nat) :
    detector.fires (run x u) ↔ time xs+u=report xs.length ∧ x (mouth xs)=true :=
  after xs.length (time xs) (Nat.le_of_lt (chronological xs).2)
    (fun i l => (a i l).trans (waiting xs c i l)) u

theorem whole {x : Row} (a : ∀i<mouth xs,x i=sample xs c i) :
    detector.eventually x ↔ x (mouth xs)=true :=
  controlled xs.length (time xs) (Nat.le_of_lt (chronological xs).2)
    (fun i l => (a i l).trans (waiting xs c i l))

theorem robust {y : Nat → Row} (h : ∀i<mouth xs,y 0 i=sample xs c i)
    (q : Front y (mouth xs) (travel xs)) :
    (∀u≤travel xs,¬detector.fires (y u)) ∧
    ∀u,detector.fires (run (y (travel xs)) u) ↔ u=residual xs.length ∧ y 0 (mouth xs)=true :=
  exclusive xs.length (time xs) (Nat.le_of_lt (chronological xs).2)
    (fun i l => (h i l).trans (waiting xs c i l)) q

theorem journey (t : Nat) (h : t≤travel xs) :
    Clear (run (sample xs c) t) (mouth xs-↑t) (travel xs-t) ∧
      run (physical xs c) (time xs+t) (mouth xs-↑t)=c := by
  have g := clear xs.length (time xs) (Nat.le_of_lt (chronological xs).2)
  have w : Clear (sample xs c) (mouth xs) (travel xs) :=
    fun i a b => (waiting xs c i b).trans (g i a b)
  have q := (ordinary (sample xs c) (mouth xs) (travel xs)).east w t h
  rw [run_add]
  exact ⟨q.1,q.2.trans (contact xs c)⟩

def edit := flip (sample xs c) (mouth xs)
def viewed := Fork.viewed (clock xs c) (address xs+1) (time xs) 0

theorem cut : Fork.cut (clock xs c) (address xs+1) (time xs)=edit xs c := by
  rw [Fork.cut,location]
  rfl

theorem single (i : Int) : edit xs c i≠sample xs c i ↔ i=mouth xs := by
  by_cases h : i=mouth xs <;> simp [edit,flip,trial,h]

theorem intervention : detector.eventually (edit xs c) ↔ c=false := by
  have a : ∀i<mouth xs,edit xs c i=sample xs c i := by
    intro i l
    rw [edit,flip,trial,if_neg (by omega)]
  rw [whole xs c a,edit,flip,trial,if_pos rfl,contact,Bool.not_eq_true']

theorem noHigh (j : Nat) (w : Word) :
    ¬(clock xs true).parse (viewed xs true) j (true::w)=true :=
  Fork.noOne (c:=clock xs true) (n:=age xs) (j:=address xs) (v:=[false,true])
    (positiveRank xs) (Fork.contrast (t:=time xs) (d:=0) (m:=age xs) rfl) j w

theorem erased : ¬(clock xs true).Mark program.size 3 (viewed xs true) := by
  rintro ⟨j,w,_,p⟩
  exact noHigh xs j w p

theorem veto :
    let q := clock xs true
    q.Mark program.size 3 (q.row (age xs)) ∧
    q.tap (3*index xs+1)+↑(time xs)=mouth xs ∧
    run q.x (time xs) (mouth xs)=true ∧
    ¬q.Mark program.size 3 (Fork.viewed q (3*index xs+1) (time xs) 0) ∧
    detector.eventually q.x ∧
    ¬detector.eventually (Fork.cut q (3*index xs+1) (time xs)) := by
  refine ⟨(qualified xs true).mpr rfl,location xs true,contact xs true,erased xs,
    (result xs true).mpr ((decision xs true).mpr rfl),?_⟩
  change ¬detector.eventually (Fork.cut (clock xs true) (address xs+1) (time xs))
  rw [cut,intervention]
  decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sluice
