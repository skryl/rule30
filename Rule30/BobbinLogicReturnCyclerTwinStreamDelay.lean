import Rule30.BobbinLogicReturnCyclerTwinStreamQueue

/-! Delaying each input field separately keeps the installation
polynomial. The two fixed fields of each bit erase after reading it.
The inside of the stack sees five repetitions of phase four. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream
open HiddenTile.Ivy.Fifo (Word)
open Drift (Sends Wait flat deposit_ok)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

def firstField : Bool → Tape
  | false => [3,1,1,1,1,3,3,3]
  | true => [3,1,1,0,0,1,1,1,0,0,2,3,1,2,4,4,2,2,0,2,2,3,3]

def lastField : Bool → Tape
  | false => [3,3,1,1,0,0,0,2,2,2,0,1,4,0,3,3,1,0,3,3]
  | true => [3,3,1,1,0,0,0,2,2,2,0,1,4,0,0,3,3,1,0,3]

def delayed (e : Tape) : Nat → Word → Tape
  | n,[] => Drift.deposit n e
  | n,b::w => Drift.deposit n (firstField b)++delayed e (n+5) w++Drift.deposit n (lastField b)

theorem firstFieldOK (b : Bool) : Sends (phases b) (firstField b) (flat 5) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem lastFieldOK (b : Bool) :
    Sends (flat 5) (lastField b) ((phases b).tail++[0]) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem pending {n m : Nat} {u v : Tape} (h : Wait (n+m) u v) :
    ∃t,Wait n u t ∧ Wait m t v := by
  rw [Wait,flat.add,Sends,Action.extend,Action.below.append] at h
  have i := List.append_inj_left h.1 (Action.length _ _)
  rw [i] at h
  exact ⟨_,⟨i,rfl⟩,List.append_cancel_left h.1,h.2⟩

theorem aged (e : Tape) (n : Nat) (w : Word) :
    ∃t,Wait n (delayed e n w) t ∧ Ready e w t := by
  induction w generalizing n with
  | nil => exact ⟨e,deposit_ok n e,rfl⟩
  | cons b w ih =>
    obtain ⟨u,h,i⟩ := ih (n+5)
    obtain ⟨t,j,q⟩ := pending h
    have f := ((deposit_ok n (firstField b)).join j).join (deposit_ok n (lastField b))
    refine ⟨_,f,u,?_,i⟩
    have v := ((firstFieldOK b).join q).join (lastFieldOK b)
    rw [List.nil_append,List.append_nil] at v
    exact v

theorem available (e : Tape) (w : Word) : Ready e w (delayed e 0 w) := by
  obtain ⟨v,j,i⟩ := aged e 0 w
  have h : delayed e 0 w=v := j.2
  rwa [h]

theorem checkpoints (e : Tape) (v w z : Word) :
    let x := Energy.literal 0 (bank v++delayed e 0 (w++z))
    ∃t, Ready e z t ∧ read x (stamp x (5*w.length))=⟨0,bank (run v w)++t⟩ := by
  dsimp only
  obtain ⟨t,j,g⟩ := (available e (w++z)).prefix v
  refine ⟨t,j,?_⟩
  rw [Fifo.exact,Energy.install,g]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream
