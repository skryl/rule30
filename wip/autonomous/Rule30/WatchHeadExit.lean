import Rule30.WatchHeadRun
import Rule30.WatchHeadPersistent
import Rule30.WatchRayExit

/-!
The same read heads can run as a finite train on the period-155
wall. An arbitrary stationary program receives the last live value.
-/
namespace Rule30.Watched.Control.Motion.Head.Block

open FeedRail Store
open Twelve.Guard (countFor deadline)

def Margin (m : Block) (k : Nat) := ∀ {p : Rail} {a : Nat},
  Ground p a → 1<a → Ground (m.route p) (k+a)

theorem Margin.next {m n : Block} {k l : Nat} (h : Margin m k) (e : Margin n l) :
    Margin (m.next n) (k+l) := by
  intro p a g f
  rw [Nat.add_assoc]
  exact h (e g f) (by omega)

theorem Margin.chain {α : Type} {ms : α → Block} {ks : α → Nat}
    (h : ∀ i,Margin (ms i) (ks i)) (is : List α) :
    Margin (Block.chain (is.map ms)) (is.map ks).sum := by
  induction is with
  | nil =>
    intro p a g f
    simpa [Block.chain,nil] using g
  | cons i is ih => exact Margin.next (m:=ms i) (n:=Block.chain (is.map ms)) (k:=ks i) (l:=(is.map ks).sum) (fun g e => h i g e) (fun g e => ih g e)

def startAt (m : Block) := m.span+distance m.steps
def back (m : Block) (ops : List Instruction) := rail m.steps (train ops probe)
def patch (m : Block) (ops : List Instruction) := m.route (m.back ops)
def initial (m : Block) (x : Nat) (ops : List Instruction) :=
  shift m.startAt (build (m.patch ops) x)
def length (m : Block) (k : Nat) (ops : List Instruction) :=
  k+(distance m.steps+spanFor m.steps ops)

theorem encoded (ms : Code Block) (ks : Code Nat) (xs : Code Nat)
    (ops : Code (List Instruction)) (w : List Bool) (h : Margin (ms w) (ks w)) :
    let n := fun v => (ms v).startAt
    let a := fun v => (ms v).length (ks v) (ops v)
    let p := fun v => (ms v).patch (ops v)
    (FeedRail.encoding n a p xs).row w=(ms w).initial (xs w) (ops w) := by
  apply FeedRail.encoded
  exact h (final_ground _ _) (by unfold distance countFor;omega)

private theorem place (x d : Nat) (cs : List Nat) :
    shift (distance d) (build (rail d cs) x)=
      Twelve.start (countFor d) (countFor d) x cs := by
  apply FeedRail.place _ _ (Twelve.extract _ _)
  intro j hj
  have f (z : Nat) : (Twelve.pack (countFor d) z).testBit j=(1992:Nat).testBit (j%12) := by
    have k : Match (Twelve.pack (countFor d) z >>> (12*(j/12))) 1992 12 :=
      Match.same (Twelve.count _ z (by omega))
    have u := k (j%12) (by omega)
    rw [Nat.testBit_shiftRight,show 12*(j/12)+j%12=j by omega] at u
    exact u
  rw [f,f]

theorem schedule {m : Block} {x : Nat} {b : Bool} (h : m.good x)
    (tag : Twelve.Tag (m.update x) b) (ops : List Instruction) :
    match verdict ops b with
    | none => ¬alarm.eventually (m.initial x ops)
    | some i => First (m.initial x ops) (deadline m.steps+(100*i+1)) := by
  have e : run (m.initial x ops) m.steps=
      Twelve.start (countFor m.steps) (countFor m.steps) (m.update x) (train ops probe) := by
    rw [initial,startAt,shifts,moved,moved,patch,←Vault.frame,m.done h,back,place]
  have s := Twelve.Guard.buffered (d:=countFor m.steps) (by unfold countFor;omega) e
  obtain ⟨u,v⟩ := Twelve.transfer tag (countFor m.steps) (train ops probe)
  rw [Twelve.phase,decide_eq_false (by unfold countFor;omega : ¬countFor m.steps%2=1),
    Bool.xor_false] at u
  have g := s.trans v
  have k := exact_time ops u
  cases z : verdict ops b <;> rw [z] at k
  · exact mt g.eventual.mp k
  rename_i i
  exact g.completes (n:=100*i+1) k

end Rule30.Watched.Control.Motion.Head.Block
