import Rule30.QuickStopPairFeed

/-! One local tape and write decoder works for every input. All
conditional writes and subsequent rereads occur in the original orbit. -/
namespace Rule30.Quick.Stop.Free.Port.PairFeed

open Tandem (bits wires count writes)

abbrev Check (a b : Bool) (j : Nat) :=
  let z := packed a b j
  let p := bits z
  read p=queue a b j ∧ z%2^20=0xa5a8e ∧
    choose (sample z)=(if j=count a b then 2 else 0) ∧
    (j<count a b → front p=(queue a b j).headD false ∧
      (front p && enable p)=writes a b j)

set_option maxHeartbeats 4000000 in
private theorem check : ∀ a b : Bool,∀ j : Fin 10,j.val≤count a b → Check a b j.val := by
  decide +kernel

variable {a b : Bool} {j : Nat}

theorem measured (l : j≤count a b) :
    tape (command a b j)=queue a b j ∧ Primed (command a b j) ∧
    delay (command a b j)=(if j=count a b then 2 else 0) ∧
    (j<count a b → head (command a b j)=(queue a b j).headD false ∧
      append (command a b j)=writes a b j) := by
  have u := Tandem.bound a b
  obtain ⟨w,v,p,r⟩ := check a b ⟨j,by omega⟩ l
  rw [snapshot a b l,tape,Tandem.wires_seed,delay,(east _ 27).read (by decide)]
  refine ⟨w,Port.init v,p,?_⟩
  rw [append,head,gate,Tandem.wires_seed]
  exact r

theorem accept (l : j≤count a b) :
    (tape (command a b j)=[] ↔ j=count a b) ∧
    (delay (command a b j)=2 ↔ tape (command a b j)=[]) := by
  have u := Tandem.bound a b
  obtain ⟨w,_,p,_⟩ := measured l
  have s := (source a b ⟨j,by omega⟩ l).2.1
  rw [w,p,s]
  split <;> simp_all

theorem update (l : j<count a b) :
    tape (command a b (j+1))=(tape (command a b j)).tail ++
      if append (command a b j) then Tandem.code else [] := by
  rw [(measured (a:=a) (b:=b) (j:=j+1) l).1,
    (measured (Nat.le_of_lt l)).1,((measured (Nat.le_of_lt l)).2.2.2 l).2,queue]

theorem select (l : j<count a b) :
    append (command a b j)=(decide (j%2=1) && head (command a b j)) := by
  have u := Tandem.bound a b
  obtain ⟨h,w⟩ := (measured (Nat.le_of_lt l)).2.2.2 l
  rw [h,w]
  exact (source a b ⟨j,by omega⟩ (Nat.le_of_lt l)).2.2 l

theorem simulation (l : j≤count a b) :
    tape (run (initial a b) (22*j))=
      (iterateSource CTS.next (CTS.initial Triplet.program (input a b)) j).tape := by
  have u := Tandem.bound a b
  exact (measured l).1.trans (source a b ⟨j,by omega⟩ l).1

theorem reread (a b : Bool) :
    (a=true ∨ b=true → head (command a b 5)=false ∧ head (command a b 6)=true) ∧
    (a=true ∧ b=true → head (command a b 7)=false ∧ head (command a b 8)=true) := by
  have m (j : Nat) (l : j<count a b) :
      head (command a b j)=(queue a b j).headD false :=
    ((measured (Nat.le_of_lt l)).2.2.2 l).1
  constructor
  · intro e
    have p : 6<count a b := by cases a <;> cases b <;> first | decide | simp at e
    rw [m 5 (by omega),m 6 p]
    cases a <;> cases b <;> first | decide | simp at e
  rintro ⟨u,v⟩
  subst a
  subst b
  rw [m 7 (by decide),m 8 (by decide)]
  decide

end Rule30.Quick.Stop.Free.Port.PairFeed
