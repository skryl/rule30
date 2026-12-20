import Rule30.BobbinLogicTailMirrorCarryHalt

/-! A single computed bit can halt the source or keep m+1 generators
running on the same tape. Each live marker writes a new high at every
three-sweep boundary while restoring itself. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Gate
open HiddenTile.Ivy.Fifo (line)
open Action (rep)
open Drift (flat Sends)
set_option Elab.async false

def zeros (m : Nat) : Tape := List.replicate m 0
def emitters (m k : Nat) := rep (ones k++[4]) m
def panel (n m k : Nat) := ones (n+1)++emitters (m+1) k

theorem inactive (m : Nat) : send 1 (zeros m)=⟨1,ones m⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [zeros,List.replicate_succ,ones,List.replicate_succ]
    exact congrArg (pre [1]) ih

theorem active (m : Nat) : send 4 (zeros m)=⟨4,emitters m 0⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [zeros,List.replicate_succ]
    exact congrArg (pre [4]) ih

theorem disabled (n m : Nat) :
    result ⟨n,false⟩ .start (zeros m)=⟨1,ones (n+1+m)⟩ := by
  change pre (ones n++[1]) (send 1 (zeros m))=_
  rw [inactive,ones_add,ones_add]
  rfl

theorem enabled (n m : Nat) :
    result ⟨n,true⟩ .start (zeros m)=⟨4,panel n m 0⟩ := by
  change pre (ones n++[1,4]) (send 4 (zeros m))=_
  rw [active,pre,panel,ones_add,List.append_assoc,List.append_assoc]
  rfl

theorem output (n m k : Nat) :
    turns ⟨4,panel n m 0⟩ (3*k)=⟨4,panel n m k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have a : Sends (flat 3) [4] (flat 3) [1,4] := ⟨rfl,rfl⟩
    have b : Sends (flat 3) (ones k++[4]) (flat 3) (ones (k+1)++[4]) := by
      rw [ones_add,List.append_assoc]
      exact (keep (saved .grow) k).join a
    have c := (keep (saved .grow) (n+1)).join (Scale.copies b (m+1))
    rw [Nat.mul_succ,turns.add,ih,panel,emitters,Spool.held c.1]
    exact congrArg (State.mk 4) c.2

theorem panelLength (n m k : Nat) :
    (panel n m k).length=(n+1)+(m+1)*(k+1) := by
  have a (j : Nat) : (emitters j k).length=j*(k+1) := by
    induction j with
    | zero => simp [emitters,rep]
    | succ j ih =>
      rw [emitters,rep,List.length_append,←emitters,ih,Nat.succ_mul]
      simp [ones,Nat.add_comm]
  rw [panel,List.length_append,a,ones,List.length_replicate]

theorem persistent (n m : Nat) : ¬drains ⟨4,panel n m 0⟩ := by
  rintro ⟨j,h⟩
  have a : (turns ⟨4,panel n m 0⟩ (3*j)).ones=[] := by
    rw [show 3*j=j+2*j by omega,turns.add]
    cases k : turns ⟨4,panel n m 0⟩ j with
    | mk p v =>
      rw [k] at h
      change v=[] at h
      subst v
      have e (r : Nat) : turns ⟨p,[]⟩ r=⟨p,[]⟩ := by
        induction r with
        | zero => rfl
        | succ r ih => rw [turns,ih];rfl
      rw [e]
  rw [output] at a
  have d := panelLength n m j
  change panel n m j=[] at a
  rw [a,List.length_nil] at d
  omega

theorem signal (r : Bank) (t : List Op) (m : Nat) :
    (∃i,line source (word r t .start (zeros m)) i=[]) ↔ (execute r t).low=false := by
  rw [halt]
  cases execute r t with
  | mk n b =>
    cases b with
    | false => rw [disabled];exact iff_of_true (clearAll _) rfl
    | true => rw [enabled];exact iff_of_false (persistent _ _) (by simp)

theorem launch {r : Bank} {t : List Op} (h : (execute r t).low=true) (m k : Nat) :
    let x := word r t .start (zeros m)
    read x (stamp x (elapsed t+22+3*k))=⟨4,panel (execute r t).units m k⟩ := by
  dsimp only
  rw [Fifo.exact,turns.add,show 22=(clock .start).length by rfl,run]
  cases e : execute r t with
  | mk n b =>
    rw [e] at h
    change b=true at h
    subst b
    rw [enabled,output]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Gate
