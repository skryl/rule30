import Rule30.BobbinHingeTest

/-! A fixed layout per input length. The tested head is generated during the counter run. The physical guard uses a second circuit on the same literal input. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (Tape State phase scan turns stamp)
open Rotor.Front.Pair.Compass
open Copper.GuardDuet (Board)
set_option Elab.async false
set_option maxRecDepth 12000

open Queue.Binary (age body)
variable (p : Test) (x : Word)

def launch := p.command x.length
def rig : Board where
  program := source
  fs := Copper.GuardAtlas.code p.accept x
  seed := 0
  flip := false
  index := launch p x
  width := p.space x.length
  k := 2^p.space x.length
  room := by
    have e := p.room x.length
    rw [Copper.GuardAtlas.physicalLength,launch]
    unfold Weft.lead at e
    omega

def active := Queue.Flare.Focus.Path.live source (p.input x)
def date := (rig p x).commandAt (p.input x)

theorem labels : (rig p x).good=p.accept x ∧ (rig p x).target=p.accept x := by
  have e : (rig p x).good=p.accept x := Copper.GuardAtlas.correct _ _
  refine ⟨e,?_⟩
  rw [Board.target,e,show (rig p x).flip=false from rfl]
  simp

theorem nonempty : ∃v,line source (p.input x) (launch p x)=p.accept x::v := by
  have g := p.front x
  unfold launch
  cases h : line source (p.input x) (p.command x.length) with
  | nil => rw [h] at g;contradiction
  | cons b u =>
    rw [h] at g
    exact ⟨u,congrArg (·::u) (Option.some.inj g)⟩

theorem matched : (rig p x).Matches (p.input x) := by
  obtain ⟨v,e⟩ := nonempty p x
  refine ⟨?_,⟨v,by rw [(labels _ _).2];exact e⟩,p.narrow x⟩
  intro j a z
  have b := blankAt (w:=p.input x) (i:=j) (j:=launch p x) z (Nat.le_of_lt_succ a)
  rw [e] at b
  contradiction

theorem before {i : Nat} (h : i≤launch p x+1) : active p x i :=
  (matched p x).activeTo i h

theorem dateEq {i : Nat} (h : active p x i) :
    date p x i=(rig p x).rate*age i (line source (p.input x) i) := by
  have g := (Queue.Binary.reaches ((rig p x).initialAge (p.input x)) h).2.1
  change Copper.GuardDuet.Board.epoch (p.input x)+(rig p x).stamp (p.input x) i=age _ _ at g
  rw [date,Board.commandAt,g]
  rfl

theorem last (q : p.accept x=true) :
    ∃i,active p x i ∧ line source (p.input x) i=[] ∧ i≤launch p x+p.space x.length := by
  suffices a : ∀m,line source (p.input x) m=[] →
      ∃i,active p x i ∧ line source (p.input x) i=[] ∧ i≤m from
    a _ (p.enough x q)
  intro m
  induction m with
  | zero => intro h;exact ⟨0,before _ _ (Nat.zero_le _),h,Nat.le_refl _⟩
  | succ m ih =>
    intro h
    by_cases u : line source (p.input x) m=[]
    · obtain ⟨i,a,b,c⟩ := ih u
      exact ⟨i,a,b,Nat.le_succ_of_le c⟩
    refine ⟨m+1,?_,h,Nat.le_refl _⟩
    intro j g v
    exact u (blankAt (w:=p.input x) (i:=j) v (Nat.le_of_lt_succ g))

theorem forever (e : p.accept x=false) (i : Nat) : active p x i := by
  intro j _ v
  exact Bool.false_ne_true (e.symm.trans (p.correct _ j v))


end Rule30.ForwardLoom.Bobbin.Hinge
