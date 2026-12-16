import Rule30.PentaTollReports
import Rule30.PentaSpliceSignalReserve

/-! Associate the continuation after any single intervention
with the actual cyclic tag configuration on each later turn. -/
namespace Rule30.Penta.Toll.Continue
open Rule30.Penta.Splice (op)
open Rule30.Penta.Splice.Bell.Tag (pair)
open Rule30.Penta.Splice.Chime (Source)
open Rule30.Penta.Splice.Signal (advance bit mode update)
open Rule30.Penta.Splice.Signal.Fork (post rerun setNow)
open CTS (Config halted)
set_option Elab.async false
variable {u : Source} {d c : Bool} {i k : Nat}

def Link (u : Source) (k : Nat) (a : Config u.program) : Option Bool → Prop
  | none => halted a
  | some b => a=u.cfg (2*k) (pair b)

def resume (u : Source) (i : Nat) (c : Bool) (n : Nat) :=
  iterateSource CTS.next (post u i c) n

theorem next (u : Source) (i : Nat) (c : Bool) (k : Nat) :
    resume u i c (k+1)=CTS.next (resume u i c k) := by
  have h (v : Config u.program) :
      iterateSource CTS.next v (k+1)=CTS.next (iterateSource CTS.next v k) := by
    induction k generalizing v with
    | zero => rfl
    | succ k ih => exact ih (CTS.next v)
  exact h _

theorem finished {a : Config u.program} (g : halted a) : halted (CTS.next a) := by
  rw [CTS.next,show a.tape=[] from g]
  exact g

theorem Link.step {a : Config u.program} {v : Option Bool} (g : Link u k a v) :
    Link u (k+1) (CTS.next (CTS.next a)) (advance u k v) := by
  cases v with
  | none => exact finished (finished g)
  | some b =>
    have z := u.rule k 0 (by decide)
    simp only [Nat.add_zero] at z
    rw [Link] at g
    change Link u _ _ (update u k (some (bit u k || b)))
    rw [g,pair,u.tick,z,update]
    cases b
    · rw [if_neg (by decide),u.tick,u.rule k 1 (by decide),if_pos (by decide),List.nil_append]
      unfold Splice.Chime.Source.append
      simp only [show decide (1=0)=false by decide,mode,bit]
      split <;> simp only [Link,show 2*(k+1)=2*k+1+1 by omega] <;> rfl
    rw [if_pos rfl,List.singleton_append,u.tick,if_neg (by decide)]
    unfold Splice.Chime.Source.append
    simp only [decide_true,mode,bit]
    split <;> simp only [Link,show 2*(k+1)=2*k+1+1 by omega] <;> rfl

theorem follows (h : u.Clear d i) (c : Bool) (j : Nat) :
    Link u (i+1+j) (resume u i c (2*j)) (rerun u d i c (i+1+j)) := by
  induction j with
  | zero =>
    rw [Nat.add_zero,setNow h,update]
    change Link u _ (post u i c) _
    rw [post]
    split <;> rfl
  | succ j ih =>
    rw [←Nat.add_assoc,show 2*(j+1)=2*j+1+1 by omega,next,next,
      Splice.Signal.Fork.later (by omega : i<i+1+j)]
    exact ih.step

theorem empty (h : u.Clear d i) (c : Bool) (j : Nat) :
    Gate.phase (rerun u d i c (i+1+j))=2 ↔ halted (resume u i c (2*j)) := by
  rw [Gate.atTwo]
  have q := follows h c j
  cases e : rerun u d i c (i+1+j) with
  | none => rw [e] at q;exact ⟨fun _ => q,fun _ => rfl⟩
  | some b =>
    rw [e,Link] at q
    rw [q]
    simp [halted,Splice.Chime.Source.cfg,pair]

end Rule30.Penta.Toll.Continue
