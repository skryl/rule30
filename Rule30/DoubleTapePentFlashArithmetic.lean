import Rule30.DoubleTapePentFlashCode
import Rule30.DoubleTapePentTransfer

/-!
Live monitoring of all limb and bank outputs. This same row has
the original full trace of four successive writes per input bit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Flash
open Arithmetic Two.Feedback
set_option Elab.async false

theorem track (p : Stream) (n : Nat) (s : State) : Track p s (input p n s) n := by
  refine ⟨fun i le => (prepared p n s le).2,?_⟩
  intro i lt
  exact ⟨_,(prepared p n s (Nat.le_of_lt lt)).current lt⟩

theorem constant (u : Train) : Regular 40 u.script := by
  intro i
  have e := u.duration i
  unfold Loop.period at e
  omega

def stream (u : Train) (n : Nat) (s : State) := input u.script (u.offset n) s

theorem continuous (u : Train) (s q : State) (t : Nat) :
    (alarm 40 q).fires (run (u.input s) t) ↔
      ∃ i,t=8756*i+1508 ∧ Stream.state u.script s (i+1)=q :=
  live (constant u) (by decide) _ _ _

theorem observed (u : Train) (n : Nat) (s q : State) (t : Nat) :
    (alarm 40 q).fires (run (stream u n s) t) ↔
      ∃ i,i<u.offset n ∧ t=8756*i+1508 ∧ Stream.state u.script s (i+1)=q :=
  report (constant u) (by decide) _ _ _ _

theorem boundary (u : Train) (n h : Nat) (s q : State) (le : u.offset (h+1)≤u.offset n) :
    (alarm 40 q).fires (run (stream u n s) (8756*(u.offset (h+1)-1)+1508)) ↔
      u.phase s (h+1)=q := by
  have g := u.grows h
  have z := (display (constant u) s (show u.offset (h+1)-1<u.offset n by omega)).read (r:=q)
  rw [Nat.sub_add_cancel (by omega),u.control] at z
  exact z

theorem debits (u : Train) (n h : Nat) (s : State) (le : u.offset (h+1)≤u.offset n) :
    let x := stream u n s
    let y := run x (u.date h)
    let b := u.bank h
    let a := Pent.read y
    b.trace y a b.n ∧ b.word y Five.Fourth.source=b.bits ∧
    (Arithmetic.value (b.word y (Limb.write 3))+a.val)%b.modulus=b.amount ∧
    Pent.read (run x (u.date (h+1)))=Limb.failed a b.amount := by
  obtain ⟨r,e,g⟩ := u.block (track u.script (u.offset n) s) le
  dsimp only [stream]
  rw [r,g,Train.phase]
  exact ⟨e,(Bank.written e).1,Bank.charged e,rfl⟩

def word (u : Job) (s : State) := stream u.train 2 s

theorem requested (u : Job) (q : State) :
    (alarm 40 q).fires (run (word u 4) (8756*u.x.more+1508)) ↔
      min u.x.amount 4=q.val := by
  have a := boundary u.train 2 0 4 q (Nat.le_of_lt (u.train.grows 1))
  have e : u.train.offset 1-1=u.x.more := by
    change 0+(u.x.more+1)-1=u.x.more
    omega
  rw [e] at a
  change _ ↔ u.request 4=q at a
  rw [Fin.ext_iff,Job.request,Arithmetic.request] at a
  exact a

theorem answer (u : Job) (s q : State) :
    (alarm 40 q).fires (run (word u s) (8756*(u.x.n+u.y.n-1)+1508)) ↔
      u.result s=q := by
  have a := boundary u.train 2 1 s q (Nat.le_refl _)
  have e : u.train.offset 2=u.x.n+u.y.n := by
    change 0+u.x.n+u.y.n=_
    rw [Nat.zero_add]
  rw [e] at a
  exact a

theorem enough (u : Job) :
    (alarm 40 4).fires (run (word u 4) (8756*(u.x.n+u.y.n-1)+1508)) ↔
      min u.x.amount 4≤u.y.amount := by rw [answer,u.enough]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Flash
