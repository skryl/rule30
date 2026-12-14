import Rule30.WatchDecoder

/-!
A complete block loads the result after the two arguments have
vanished from the left controller and from the first 32 sites to
the right. Its successor can contain any sequence of commands.
-/
namespace Rule30.Watched.Control.Store.Replay

open Gates (Op result)

def block (g : Op) (a b : Bool) :=
  rinse++train (Recall.ops a b) (route g)

def stage (g : Op) (a b : Bool) (cs : List Nat) (w : Nat) :=
  input (block g a b++cs) w

theorem cost_block (g : Op) (a b : Bool) : (plan (block g a b)).length=2900 := by
  rw [block,charge,rinse_length,duration,cost_route]
  rw [show (Recall.ops a b).length=3 by rfl]

theorem phase (g : Op) (a b : Bool) (cs : List Nat) (w : Nat) :
    stage g a b cs w=input (rinse++train (Recall.ops a b) (route g++cs)) w := by
  simp only [stage,block,train,List.append_assoc]

theorem checkpoint (g : Op) (a b : Bool) (cs : List Nat) (w : Nat) :
    Held (saved w a b) false ∧
    Gap (stage g a b cs w) 2694 (input (route g++cs) (saved w a b)) := by
  rw [phase]
  have t := rearm (train (Recall.ops a b) (route g++cs)) w
  obtain ⟨p,q⟩ := continuation (Recall.ops a b) (route g++cs) (armed w)
    (by simp [Recall.ops,runs,exit])
  exact ⟨p,t.trans q⟩

theorem load (g : Op) (a b : Bool) (cs : List Nat) (w : Nat) :
    Held (finish g w a b) (result g a b) ∧
    Gap (stage g a b cs w) 2900 (input cs (finish g w a b)) := by
  obtain ⟨u,v,_⟩ := readout g cs w a b
  exact ⟨u,(checkpoint g a b cs w).2.trans v⟩

theorem loaded (g : Op) (a b : Bool) (cs : List Nat) (w : Nat) :
    run (stage g a b cs w) 2900 2=result g a b := by
  rw [(load g a b cs w).2.eq,stored _ (load g a b cs w).1]

theorem frame (g : Op) (a b : Bool) (w : Nat) :
    feed (plan (block g a b)) (w <<< 1)=finish g w a b <<< 1 := by
  have e (u v : List Nat) : plan (u++v)=plan u++plan v := by simp [plan]
  rw [block,train,e,e,append,append,←fresh_trace,
    trace _ (armed w) (by simp [Recall.ops,runs,exit])]
  exact (readout g [] w a b).2.2.symm

theorem cleared (g : Op) (cs : List Nat) (a b c d : Bool) (w z : Nat)
    (i : Int) (h : i≤32) :
    run (stage g a b cs w) 2694 i=run (stage g c d cs z) 2694 i := by
  rw [(checkpoint g a b cs w).2.eq,(checkpoint g c d cs z).2.eq,
    input,input,launch,launch]
  by_cases hi : 1≤i
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
    rw [right,right]
    rw [Match.same (n:=32) (shared w a b) j (by omega),
      Match.same (n:=32) (shared z c d) j (by omega)]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
  rw [left,left]

theorem simultaneous (g k : Op) (a b : Bool) (cs : List Nat) (w : Nat) :
    run (stage g a b cs w) 2694 (access k)=result k a b := by
  obtain ⟨l,_,p⟩ := position k w a b
  rw [(checkpoint g a b cs w).2.eq,show (↑(access k):Int)=2+↑(access k-2) by omega,operand,p]

theorem station (g : Op) (a b : Bool) (cs : List Nat) (w : Nat) :
    let s := stage g a b cs w
    run s 2394 (-5)=a ∧ run s 2394 2=true ∧
    run s 2494 (-5)=b ∧ run s 2494 2=(!a) ∧
    run s 2594 2=(!(!a && b)) ∧ run s 2694 2=false ∧
    run s 2900 2=run s 2694 (access g) := by
  dsimp only
  let tail1 := train [.nand b,.clear] (route g++cs)
  let tail2 := train [.clear] (route g++cs)
  obtain ⟨p,q⟩ := apply_instruction (.nand a) tail1 (armed w) rfl
  obtain ⟨r,t⟩ := apply_instruction (.nand b) tail2 p rfl
  have x : run (stage g a b cs w) 2394=input (packet (.nand a)++tail1) (fresh w) := by
    rw [phase,(rearm _ _).eq,Recall.ops,step_train]
  have u : run (stage g a b cs w) 2494=
      input (packet (.nand b)++tail2) (update (.nand a) (fresh w)) := by
    rw [show 2494=2394+100 by decide,run_add,x,q.eq]
    simp only [tail1,step_train,tail2]
  refine ⟨by rw [x,data],by rw [x,stored _ (armed w)],by rw [u,data],?_,?_,?_,?_⟩
  · rw [u,stored _ p]
    simp [write]
  · rw [show 2594=2494+100 by decide,run_add,u,t.eq,stored _ r]
    simp [write]
  · rw [(checkpoint g a b cs w).2.eq,stored _ (checkpoint g a b cs w).1]
  rw [loaded,simultaneous]

end Rule30.Watched.Control.Store.Replay
