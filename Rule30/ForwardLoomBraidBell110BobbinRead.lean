import Rule30.ForwardLoomBraidBell110BobbinClock

namespace Rule30.ForwardLoom.Bobbin.Port
open Rule30.HiddenTile
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rule30.ForwardLoom.Braid.Bell110Dock
open Rule30.ForwardLoom.Braid.Bell110Dock.East
open Rule30.ForwardLoom.Braid.Bell110Dock.East.Link (Ladder.install)

open Fifo (compiled)
open Flare.Focus.Path (live state successor)

/-! An external reader only advances from a verified visit. This
prevents a transient empty band inside a transition from counting. -/
def Visit (c : Fast.Clock) : Nat → Nat → Prop
  | 0,t => t=0
  | k+1,t => ∃s d,Visit c k s ∧ Binary.Move c (Fast.shape source) (c.row s) d ∧ t=s+d

def Stop (c : Fast.Clock) (k t : Nat) :=
  Visit c k t ∧ Binary.parse c 21 (c.row t) k []=true

def FirstEmpty (w : Word) (k : Nat) :=
  (∀i,i<k → line source w i≠[]) ∧ line source w k=[]

variable {n k t : Nat} {w : Word} {c : Fast.Clock}

theorem current {u : Word} (e : c.E=Binary.age 0 u)
    (h : Flare.Focus.Path.live source u k) :
    Binary.State c (state source u k) (Binary.elapsed source u k) := by
  obtain ⟨a,b,d⟩ := Binary.reaches e h
  exact ⟨k,a,b,d⟩

theorem exactVisit {u : Word} (g : Binary.Loaded c source) (e : c.E=Binary.age 0 u) :
    Visit c k t ↔ Flare.Focus.Path.live source u k ∧ t=Binary.elapsed source u k := by
  induction k generalizing t with
  | zero =>
    have q : Flare.Focus.Path.live source u 0 := by intro;omega
    rw [Visit,and_iff_right q,Binary.elapsed,
      show (state source u 0).tape=u from rfl,Nat.sub_self]
  | succ k ih =>
    rw [Visit]
    constructor
    · rintro ⟨s,d,a,b,rfl⟩
      obtain ⟨l,rfl⟩ := (ih (t:=s)).mp a
      have v := ((Binary.transition c g (current e l)).1.mp ⟨d,b⟩)
      have p : Flare.Focus.Path.live source u (k+1) := by
        intro i m
        by_cases eq : i=k
        · subst i;exact v
        exact l i (by omega)
      obtain ⟨_,_,_,_,m,f,_⟩ := Binary.move g e p
      exact ⟨p,by rw [(m d).mp b,f]⟩
    rintro ⟨l,rfl⟩
    obtain ⟨_,_,d,_,a,b,_⟩ := Binary.move g e l
    exact ⟨_,d,ih.mpr ⟨fun i m => l i (by omega),rfl⟩,(a d).mpr rfl,b.symm⟩

theorem noAmbiguity {u : Word} (g : Binary.Loaded c source) (e : c.E=Binary.age 0 u)
    (q : Visit c k t) (j : Nat) (v : Word) :
    Binary.parse c 21 (c.row t) j v=true ↔ j=k ∧ v=line source u k := by
  obtain ⟨l,rfl⟩ := (exactVisit g e).mp q
  obtain ⟨_,f,a⟩ := Binary.reaches e l
  have z := Binary.parsed c f a j v
  rw [eq_comm (a:=k)] at z
  exact z

theorem exactStop {u : Word} (g : Binary.Loaded c source) (e : c.E=Binary.age 0 u) :
    Stop c k t ↔ FirstEmpty u k ∧ t=Binary.elapsed source u k := by
  constructor
  · rintro ⟨v,b⟩
    obtain ⟨l,rfl⟩ := (exactVisit g e).mp v
    exact ⟨⟨l,((noAmbiguity g e v _ _).mp b).2.symm⟩,rfl⟩
  rintro ⟨⟨l,b⟩,rfl⟩
  have v := (exactVisit g e (k:=k)).mpr ⟨l,rfl⟩
  exact ⟨v,(noAmbiguity g e v _ _).mpr ⟨rfl,b.symm⟩⟩

theorem actualStop (n : Nat) (w : Word) (k t : Nat) :
    Stop (sender n w) k t ↔
      FirstEmpty (compiled w) k ∧ t=Binary.elapsed source (compiled w) k :=
  exactStop (loaded n w) rfl

end Rule30.ForwardLoom.Bobbin.Port
