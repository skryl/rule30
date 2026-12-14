import Rule30.WatchSlots

/-!
For any binary operation h, the second decoder changes (q,r) into
(h(q,r),r) at the same two physical sites, even though its opening
clear has moved all distinctions beyond site 36.
-/
namespace Rule30.Watched.Control.Store.Replay.Dual

open Gates (Op result)

def reader (g : Op) : List Nat :=
  match g.val with
  | 0 => [1,3,9,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 1 => [9,8,12,5,12,11,7,8,12,11,12,12,10,9,5,11,7,1,4,10,7,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 2 => [9,7,3,9,11,10,10,7,11,5,11,7,7,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 3 => [11,9,12,9,7,8,11,3,3,10,6,12,12,11,11,1,11,8,8,1,2,9,7,9,5,10,1,9,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 4 => [9,10,12,8,9,7,12,12,8,12,11,8,10,8,10,5,6,10,6,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 5 => [11,9,12,7,8,11,9,10,10,10,7,7,9,8,3,1,11,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 6 => [2,12,12,9,9,5,8,8,11,12,10,12,12,5,11,5,4,1,0,12,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 7 => [9,11,10,5,12,10,3,11,8,11,12,10,11,12,12,12,7,10,1,8,1,12,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 8 => [12,10,7,9,11,4,4,7,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 9 => [8,7,12,1,9,11,12,5,7,12,11,11,7,11,9,12,5,3,1,11,10,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 10 => [10,10,1,10,5,12,1,10,11,12,12,9,3,10,7,5,3,6,11,12,9,9,1,9,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 11 => [11,5,6,5,10,3,10,12,10,10,9,12,7,10,11,7,7,7,5,1,9,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 12 => [9,7,11,5,10,10,10,12,3,10,11,12,10,9,3,8,11,1,5,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 13 => [4,11,3,11,12,12,11,10,10,8,9,7,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | 14 => [11,9,10,12,7,9,9,8,12,5,12,12,7,10,10,11,12,3,8,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
  | _ => [3,7,7,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]

def action (g : Op) := packet .clear++reader g

def output (g : Op) (w : Nat) := out (action g) (w <<< 1)

def archive (q r : Bool) := feed (plan (packet .clear)) (reference q r)

theorem action_cost : ∀ g : Op, (plan (action g)).length=400 := by decide +kernel

private theorem archive_table : ∀ q r : Bool, archive q r%2^36=0xaaaaaaaa4 ∧
    (archive q r).testBit 63=q ∧ (archive q r).testBit 99=r := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 12000000 in
private theorem table : ∀ g : Op, ∀ q r : Bool,
    let x := reference q r
    let y := feed (plan (action g)) x
    legal (action g) x=true ∧ fits y (result g q r)=true ∧ y.testBit 9=r := by decide +kernel

variable {w : Nat} {q r : Bool}

theorem displaced (h : Pair w q r) (g : Op) (cs : List Nat) :
    let s := input (action g++cs) w
    run s 100 2=false ∧ run s 100 64=q ∧ run s 100 100=r ∧
    (update .clear w <<< 1)%2^36=0xaaaaaaaa4 := by
  have m : Match (w <<< 1) (reference q r) (516+(plan (packet .clear)).length) := h
  have a := (transfer _ m).2
  rw [single h.live.lock] at a
  obtain ⟨i,j,k⟩ := archive_table q r
  obtain ⟨u,v⟩ := apply_instruction .clear (reader g++cs) h.live rfl
  dsimp only
  rw [action,List.append_assoc,v.eq]
  refine ⟨stored _ u,?_,?_,?_⟩
  · exact (right (tape (plan (reader g++cs))) _ 63).trans ((a _ (by decide)).trans j)
  · exact (right (tape (plan (reader g++cs))) _ 99).trans ((a _ (by decide)).trans k)
  exact (Match.clip (n:=36) (fun b hb => a b (by omega))).trans i

theorem replace (h : Pair w q r) (g : Op) (cs : List Nat) :
    Held (output g w) (result g q r) ∧ (output g w).testBit 8=r ∧
    Gap (input (action g++cs) w) 400 (input cs (output g w)) := by
  have m : Match (w <<< 1) (reference q r) (216+(plan (action g)).length) := by
    rw [action_cost]
    exact h
  obtain ⟨i,j,k⟩ := table g q r
  obtain ⟨b,t,f,_⟩ := Replay.restore (action g) cs (by decide) m i j
  rw [action_cost] at t
  have z := (f 9 (by decide)).trans k
  refine ⟨b,?_,t⟩
  simpa [Nat.testBit_shiftLeft,output] using z

theorem accepts (h : Pair w q r) (g : Op) (cs : List Nat) :
    let s := input (action g++cs) w
    s 2=q ∧ s 10=r ∧ run s 400 2=result g (s 2) (s 10) ∧ run s 400 10=s 10 := by
  obtain ⟨u,v⟩ := h.bits (action g++cs)
  obtain ⟨i,j,k⟩ := replace h g cs
  dsimp only
  rw [k.eq,u,v,stored _ i]
  exact ⟨rfl,rfl,rfl,(operand _ _ 8).trans j⟩

end Rule30.Watched.Control.Store.Replay.Dual
