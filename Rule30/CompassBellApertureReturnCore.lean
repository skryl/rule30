import Rule30.WatchStaggerCode

/-!
The staggered register carries two further copies of the low digit.
Editing one copy at a single crossing can change the high digit
without changing the low digit four crossings later.
-/
namespace Rule30.Watched.Control.Twelve.Stagger.Return

open Store

def pin (u v : Bool) := if u=v then 17 else 21
def invert (x : Nat) (u v : Bool) := x ^^^ 2^pin u v

private def layer (u v : Bool) (n : Nat) : List Nat :=
  match u,v,n with
  | _,_,0 => [invert (pattern true u v) u v]
  | false,false,1 => [0x591b3fc353f]
  | false,false,2 => [0x7c550073757]
  | false,false,3 => [0x797797c353f,0x397797c353f]
  | false,true,1 => [0x638407c353f]
  | false,true,2 => [0x6c764073757]
  | false,true,3 => [0x69b397c353f,0x29b397c353f]
  | true,false,1 => [0x3acd0073757]
  | true,false,2 => [0x797797c353f]
  | true,false,3 => [pattern true false true]
  | true,true,1 => [0x16bbc873757]
  | true,true,2 => [0x19f857c353f]
  | true,true,3 => [0x3480073757]
  | _,_,_ => [pattern true u (!v)]

private def good (u v : Bool) (n : Nat) :=
  ∀ w∈layer u v n,
    Banks.check 55
      (fun z => safe 4 z && (layer u v (n+1)).contains (go 4 z%2^43)) (plan (commands 6))
      [block w]=true

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 20000 in
private theorem table : ∀ u v : Bool, ∀ i : Fin 4, good u v i.val := by
  unfold good
  decide +kernel

variable {x : Nat} {u v : Bool}

private theorem step {n : Nat} (hn : n<4) (h : x%2^43∈layer u v n) :
    safe 10 (block x)=true ∧ move x%2^43∈layer u v (n+1) := by
  have f : block x%2^55∈[block (x%2^43)] := by
    rw [List.mem_singleton]
    unfold block
    omega
  obtain ⟨t,k⟩ := certified _ (by decide) f (table u v ⟨n,hn⟩ _ h)
  rw [permitted] at t
  have j := initial (go 6 (block x)) (43+(plan (commands 4)).length)
  rw [time] at j
  obtain ⟨z,l⟩ := Replay.transfer (n:=43) (commands 4) j
  change Match (go 4 (go 6 (block x))) (go 4 (go 6 (block x)%2^55)) 43 at l
  rw [(combined 6 4 _).1,t,Bool.true_and,move,(combined 6 4 _).2,l.clip]
  rw [Bool.and_eq_true] at k
  exact ⟨z.trans k.1,by simpa [go] using k.2⟩

private theorem initial_edit (h : Word x true u v) :
    invert x u v%2^43∈layer u v 0 := by
  have b : Match (invert x u v) (invert (pattern true u v) u v) 43 := by
    intro j hj
    rw [invert,invert,Nat.testBit_xor,Nat.testBit_xor,Match.same (n:=43) h j hj]
  rw [b.clip]
  cases u <;> cases v <;> decide

private theorem run_edit (h : Word x true u v) (r k : Nat) (hr : r≤4) :
    let y := invert x u v
    safe (10*r) (pack (k+r) y)=true ∧
    go (10*r) (pack (k+r) y)=pack k (after y r) ∧
    after y r%2^43∈layer u v r := by
  induction r generalizing k with
  | zero => exact ⟨rfl,rfl,initial_edit h⟩
  | succ r ih =>
    obtain ⟨t,w,p⟩ := ih (k+1) (by omega)
    obtain ⟨b,c⟩ := step (by omega) p
    obtain ⟨e,f⟩ := through b k
    dsimp only
    rw [show k+(r+1)=k+1+r by omega,Nat.mul_succ,(combined _ _ _).1,
      (combined _ _ _).2,t,w,combine k 1,Bool.true_and,Quarter.after_add]
    exact ⟨e,f,c⟩

theorem restored (h : Word x true u v) (k : Nat) (cs : List Nat) :
    let y := invert x u v
    Word (after y 4) true u (!v) ∧
    Gap (start (k+4) (k+4) y cs) 120 (start k k (after y 4) cs) := by
  obtain ⟨t,q,e⟩ := run_edit h 4 k (by decide)
  have f := paired t q k cs
  rw [Nat.add_comm 4 k] at f
  rw [show layer u v 4=[pattern true u (!v)] by cases u <;> cases v <;> rfl,
    List.mem_singleton] at e
  exact ⟨e,f⟩

end Rule30.Watched.Control.Twelve.Stagger.Return
