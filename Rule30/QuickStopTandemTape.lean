import Rule30.QuickStopTandemRun

/-! At every visit the same fixed Boolean expressions read the entire
queue and select the write. The first positive trial is tested on
the empty queue itself. -/
namespace Rule30.Quick.Stop.Free.Port.Tandem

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
  have u := bound a b
  obtain ⟨w,v,p,r⟩ := check a b ⟨j,by omega⟩ l
  rw [snapshot a b l,tape,wires_seed,delay,(east _ 27).read (by decide)]
  refine ⟨w,Port.init v,p,?_⟩
  rw [append,head,gate,wires_seed]
  exact r

theorem accept (l : j≤count a b) :
    (tape (command a b j)=[] ↔ j=count a b) ∧
    (delay (command a b j)=2 ↔ tape (command a b j)=[]) := by
  have u := bound a b
  obtain ⟨w,_,p,_⟩ := measured l
  have s := (source a b ⟨j,by omega⟩ l).1
  rw [w,p,s]
  split <;> simp_all

theorem update (l : j<count a b) :
    tape (command a b (j+1))=(tape (command a b j)).tail ++
      if append (command a b j) then code else [] := by
  rw [(measured (a:=a) (b:=b) (j:=j+1) l).1,
    (measured (Nat.le_of_lt l)).1,((measured (Nat.le_of_lt l)).2.2.2 l).2,queue]

theorem simulation (l : j≤9) :
    tape (run initial (22*j))=
      (iterateSource CTS.next (CTS.initial Triplet.program input) j).tape := by
  have p := (measured (a:=true) (b:=true) (j:=j) l).1
  rw [command,ordinary] at p
  exact p.trans (program ⟨j,by omega⟩)

theorem change (l : j<9) :
    tape (run initial (22*(j+1)))=(tape (run initial (22*j))).tail ++
      if append (run initial (22*j)) then code else [] := by
  simpa only [command,ordinary] using update (a:=true) (b:=true) (j:=j) l

end Rule30.Quick.Stop.Free.Port.Tandem
