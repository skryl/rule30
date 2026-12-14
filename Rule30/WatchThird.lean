import Rule30.WatchTwin

/-!
Supply a fresh third bit to the first computed slot. The ordinary
NAND instruction sees both, a clear follows, then an operation
chosen by another decoder consumes the two original operands.
-/
namespace Rule30.Watched.Control.Store.Replay.Dual.Third

open Gates (Op result)

def decode (g : Op) : List Nat :=
  match g.val with
  | 0 => [7,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 1 => [15,18,11,5,16,17,16,8,17,10,1,14,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 2 => [2,16,12,16,19,19,14,16,8,1,14,1,4,11,1,0,11,11,1,8,7,6,19,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 3 => [17,17,8,14,7,19,16,8,13,8,1,10,1,11,9,12,11,1,13,5,8,3,8,7,10,13,1,13,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 4 => [9,18,17,15,16,18,12,18,16,14,8,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 5 => [6,1,11,18,13,18,16,19,10,3,8,1,4,3,9,12,11,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 6 => [15,15,15,11,15,10,6,11,13,9,13,1,15,7,5,8,5,4,9,12,5,7,10,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 7 => [3,10,18,18,13,18,19,12,18,11,12,5,7,10,6,3,0,1,5,9,7,7,3,7,4,12,3,3,3,3,3,3,3,3,3]
  | 8 => [8,13,11,9,1,13,15,14,15,5,13,10,1,4,8,3,5,10,3,2,10,10,1,0,3,5,5,13,8,7,8,3,3,3,3,3,3,3,3,3]
  | 9 => [15,15,15,11,15,10,6,11,13,9,13,1,15,7,5,8,5,4,9,12,5,7,10,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 10 => [6,1,11,18,13,18,16,19,10,3,8,7,3,3,12,12,9,11,17,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 11 => [9,18,17,15,16,17,9,18,16,8,10,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 12 => [17,17,8,14,7,19,16,8,13,8,1,10,1,11,9,12,11,1,13,5,8,3,8,7,10,13,1,13,3,3]
  | 13 => [2,10,19,10,5,18,19,19,16,3,2,3,3,1,2,4,7,5,1,2,5,4,7,7,5,7,11,3,10,8,7,3,3,3,3,3,3,3,3,3,3,3]
  | 14 => [15,11,18,19,19,16,18,18,9,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | _ => [3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]

def duration (g : Op) := if g.val=3 ∨ g.val=6 then 600 else 500

def collect (c : Bool) : List Instruction := [.nand c,.clear]

def commands (g : Op) (c : Bool) := train (collect c) (decode g)

def finalWord (g : Op) (c : Bool) (w : Nat) := out (commands g c) (w <<< 1)

def cache (q r c : Bool) := feed (plan (assemble (collect c))) (reference q r)

theorem duration_ok : ∀ g : Op, ∀ c : Bool,
    (plan (commands g c)).length=duration g ∧ duration g≤600 := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem saved : ∀ q r c : Bool,
    let x := cache q r c
    x%2^34=0x2aaaaaaa4 ∧ x.testBit 202=q ∧ x.testBit 241=r ∧
      x.testBit 85=(!(q && c)) := by decide +kernel

set_option maxHeartbeats 35000000 in
set_option maxRecDepth 6000 in
private theorem table : ∀ g : Op, ∀ q r c : Bool,
    let x := reference q r
    legal (commands g c) x=true ∧
      fits (feed (plan (commands g c)) x) (result g q c)=true := by decide +kernel

variable {w : Nat} {q r : Bool}

theorem evaluate (h : Pair w q r) (g : Op) (c : Bool) (cs : List Nat) :
    Held (finalWord g c w) (result g q c) ∧
    Gap (input (commands g c++cs) w) (duration g) (input cs (finalWord g c w)) := by
  obtain ⟨e,l⟩ := duration_ok g c
  obtain ⟨i,j⟩ := table g q r c
  have m : Match (w <<< 1) (reference q r) (16+(plan (commands g c)).length) :=
    fun k hk => h k (by omega)
  obtain ⟨u,v,_⟩ := Replay.restore (commands g c) cs (by decide) m i j
  rw [e] at v
  exact ⟨u,v⟩

theorem midway (h : Pair w q r) (g : Op) (c : Bool) (cs : List Nat) :
    let s := input (commands g c++cs) w
    s (-5)=c ∧ run s 100 2=(!(q && c)) ∧ run s 200 2=false ∧
      run s 200 203=q ∧ run s 200 242=r ∧ run s 200 86=(!(q && c)) ∧
      (memory (collect c) w <<< 1)%2^34=0x2aaaaaaa4 := by
  have n : (plan (assemble (collect c))).length=200 := trace_length _
  have m : Match (w <<< 1) (reference q r) (416+(plan (assemble (collect c))).length) := by
    rw [n]
    exact h
  have a := (transfer _ m).2
  have z : runs (collect c) q := by simp [collect,runs,exit]
  rw [trace _ h.live z] at a
  obtain ⟨x,i,j,k⟩ := saved q r c
  let rest := decode g++cs
  obtain ⟨u,v⟩ := continuation (collect c) rest h.live z
  have b : input (commands g c++cs) w=input (train (collect c) rest) w := by
    simp only [commands,train,rest,List.append_assoc]
  have y := apply_instruction (.nand c) (train [.clear] rest) h.live rfl
  have step : run (input (train (collect c) rest) w) 100 2=(!(q && c)) := by
    rw [collect,step_train,y.2.eq,stored _ y.1];rfl
  dsimp only
  rw [b]
  refine ⟨by rw [collect,step_train,data],step,?_⟩
  have p : 100*(collect c).length=200 := rfl
  rw [p] at v
  rw [v.eq]
  refine ⟨stored _ u,?_,?_,?_,?_⟩
  · exact (right (tape (plan rest)) _ 202).trans ((a _ (by decide)).trans i)
  · exact (right (tape (plan rest)) _ 241).trans ((a _ (by decide)).trans j)
  · exact (right (tape (plan rest)) _ 85).trans ((a _ (by decide)).trans k)
  exact (Match.clip (n:=34) (fun b hb => a b (by omega))).trans x

end Rule30.Watched.Control.Store.Replay.Dual.Third
