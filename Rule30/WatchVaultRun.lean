import Rule30.WatchVaultCode
import Rule30.WatchVaultCheck

/-!
An arbitrary train of reads and writes, with no intervention.
Every instruction receives the stored result of its predecessor.
-/
namespace Rule30.Watched.Control.Motion.Vault

open Store FeedRail

theorem Slot.pause (s : Slot) (d : Nat) :
    Effect s.pattern (s.after d).pattern (turns (8*d)) := by
  induction d generalizing s with
  | zero => exact Effect.skip _
  | succ d ih =>
    rw [Nat.mul_succ,Nat.add_comm (8*d) 8,turns_add,Slot.after]
    exact Effect.thenDo (Slot.kept s) (ih s.waited)

theorem Cmd.execute (c : Cmd) (s : Slot) :
    Effect s.pattern (c.next s).pattern c.code :=
  Effect.thenDo (s.pause c.delay)
    (Effect.thenDo (Transfer.read ((s.after c.delay).transfer c.arg)) (View.written (c.get s)))

theorem execute (cs : List Cmd) (s : Slot) :
    Effect s.pattern (compute cs s).pattern (program cs) := by
  induction cs generalizing s with
  | nil => exact Effect.skip _
  | cons c cs ih =>
    rw [show program (c::cs)=c.code++program cs by simp [program],compute]
    exact Effect.thenDo (c.execute s) (ih _)

theorem Cmd.expose (c : Cmd) (s : Slot) :
    Effect s.pattern (c.get s).pattern c.second := by
  rw [second,first,List.append_assoc]
  exact Effect.thenDo (s.pause c.delay) (Transfer.read ((s.after c.delay).transfer c.arg))

theorem Cmd.read (c : Cmd) (s : Slot) {x : Nat} (h : s.pattern.has x) :
    let y := result c.first x
    legal c.first x=true ∧ Duet.Holds y (answer (s.bit && c.arg)) ∧
    ((s.bit && c.arg)=true → legal carry (Duet.alter y)=true ∧
      View.low.pattern.has (result carry (Duet.alter y))) := by
  obtain ⟨a,b⟩ := s.pause c.delay h
  obtain ⟨u,v,_,_,e⟩ := (s.after c.delay).transfer c.arg b
  rw [Slot.load_bit,Slot.after_bit] at v e
  obtain ⟨_,_,_,i,j⟩ := join c.waiting (select c.arg) (fun _ => false) x
  dsimp only
  rw [first,i,j,waiting,a,u]
  exact ⟨rfl,v,e⟩

theorem computed (cs : List Cmd) (s : Slot) : (compute cs s).bit =
    cs.foldl (fun b c => !(b && c.arg)) s.bit := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => rw [compute,ih,Cmd.next_bit,List.foldl_cons]

end Rule30.Watched.Control.Motion.Vault
