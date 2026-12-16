import Rule30.DoubleRelayBobbinTrackDelay
import Rule30.CompassQueueEncoding
import Rule30.CompassQueueCheck

/-! After each finite chain of successful moving Queue restarts the
head high is read on a single raw ray at the first clearance. An empty
tape and a low head give a high on that same ray. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Contact
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

inductive Open (size d : Nat) (x : Row) : Nat → Nat → Prop where
  | start : Open size d x 0 0
  | next {n t u} : Open size d x n t → Queue.Event size d (Ruler.frame x t) false u →
      Open size d x (n+1) (t+Queue.ticks d (Ruler.frame x t) u)

variable {p : CTS.Program} {w : Word} {n t : Nat}
local notation "C" => CTS.initial p w
local notation "X" => Encoding.row (Queue.code p) w
local notation "D" => List.length (Queue.data p)

theorem Open.full (o : Open p.size D X n t) :
    (iterateSource CTS.next C n).phase=Queue.phase p (3*n) ∧
    Ruler.frame X t=Queue.install p (3*n) (iterateSource CTS.next C n).tape ∧ n≤t ∧
    t+(Queue.panel p).P*Queue.launch 0 w=
      (Queue.panel p).P*Queue.launch (3*n) (iterateSource CTS.next C n).tape := by
  induction o with
  | start =>
    rw [Ruler.origin,Queue.encoded,Nat.mul_zero,Nat.zero_add,iterateSource]
    exact ⟨Fin.ext (by simp [CTS.initial,Queue.phase]),rfl,Nat.zero_le _,rfl⟩
  | @next n t u o r ih =>
    obtain ⟨a,b,d,e⟩ := ih
    rw [b] at r
    cases g : (iterateSource CTS.next C n).tape with
    | nil =>
      rw [g] at r
      have := ((Queue.last ..).mp r).1
      contradiction
    | cons v y =>
      rw [g] at r b e
      obtain ⟨_,rfl⟩ := (Queue.step ..).mp r
      have h : iterateSource CTS.next C (n+1)=
          (⟨Queue.phase p (3*n+3),y++Queue.production p (3*n) v⟩ : CTS.Config p) := by
        rw [iter_next,CTS.next,g]
        simp only [a]
        congr 1
        · exact Fin.ext (Queue.rotation p (3*n))
        · cases v <;> simp [Queue.production]
      have z := Queue.crossed p (3*n) v y
      rw [h,Nat.mul_succ,Ruler.add,b,Queue.ticks,(Queue.hardware ..).1]
      refine ⟨rfl,Queue.result ..,?_,?_⟩
      · exact Nat.add_le_add d (Nat.mul_pos ((Queue.panel p).e.positive (Queue.panel p).i) z.1)
      change _=(Queue.panel p).P*Queue.launch (3*n+3) (y++Queue.production p (3*n) v)
      rw [←z.2,Nat.mul_add]
      omega

theorem Open.arrival (o : Open p.size D X n t) :
    Ruler.frame X t=Queue.install p (3*n) (iterateSource CTS.next C n).tape := o.full.2.1

theorem Open.phase (o : Open p.size D X n t) :
    (iterateSource CTS.next C n).phase.val=n%p.size := by
  rw [o.full.1]
  change 3*n/3%p.size=n%p.size
  rw [Nat.mul_div_cancel_left n (by decide : 0<3)]

theorem Open.long (o : Open p.size D X n t) : n≤t := o.full.2.2.1

theorem Open.unique {u : Nat} (o : Open p.size D X n t) (v : Open p.size D X n u) : t=u :=
  Nat.add_right_cancel (o.full.2.2.2.trans v.full.2.2.2.symm)

theorem opens (h : ¬CTS.halted (iterateSource CTS.next C n)) : ∃t,Open p.size D X n t := by
  induction n with
  | zero => exact ⟨0,.start⟩
  | succ n ih =>
    have l : ¬CTS.halted (iterateSource CTS.next C n) := by
      intro g
      rw [iter_next,CTS.next,show (iterateSource CTS.next C n).tape=[] from g] at h
      exact h g
    obtain ⟨t,o⟩ := ih l
    have s : Queue.State (iterateSource CTS.next C n) (Ruler.frame X t) :=
      ⟨3*n,o.full.1,o.arrival⟩
    obtain ⟨b,d,_,e,z,_⟩ := Queue.command s
    have f : false=b := by cases b with
      | false => rfl
      | true => exact False.elim (l (z.mp rfl))
    exact ⟨_,.next o ((e ..).mpr ⟨f,rfl⟩)⟩

theorem ray (q : Queue.Panel) (j : Nat) (u : Word) :
    q.after (q.deck j u) (2^j) (q.tap (j+1))=false ↔ u.head?=some true := by
  cases u with
  | nil =>
    rw [Queue.Panel.deck,q.clock,Queue.vacant,Queue.repeated,
      show q.stream (2^(j+1))=q.deck (j+1) [] by rw [Queue.Panel.deck,Queue.vacant],
      (q.touched ..).2]
    simp
  | cons b y =>
    cases b
    · rw [Queue.Panel.deck,q.clock,Queue.pause,(q.tagged ..).2]
      simp
    rw [show q.after (q.deck j (true::y)) (2^j)=q.deck (j+3) y from q.advance ..,
      (q.nextRay j y).1]
    simp

theorem Open.raw (o : Open p.size D X n t) :
    Ruler.frame X (t+(Queue.panel p).P*2^(3*n)) ((Queue.panel p).tap (3*n+1))=false ↔
      (iterateSource CTS.next C n).tape.head?=some true := by
  rw [Ruler.add,o.arrival]
  exact ray _ _ _

end Rule30.DoubleRelay.Bobbin.Track.Contact
