import Rule30.CompassBellCrestFoldPass

/-!
Translate a complete token block to actual binary cyclic tag
steps and preserve both the exact command number and the
absence of any earlier report.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold
open Pulse (Word)
open Plan (Target)
open Aligned (roots after)

def initial (u : Word) := CTS.initial target.prog u
def state (u : Word) := iterateSource CTS.next (initial u)
def Before (u : Word) (k : Nat) := ∀ j<k,¬target.marked (state u j)
def First (u : Word) (k : Nat) := Before u k ∧ target.marked (state u k)
def Silent (u : Word) := ∀ k,¬target.marked (state u k)
def Trip (u : Word) (k : Nat) (v : Word) := state u k=initial v ∧ Before u k

variable {u v w : Word} {k j : Nat}

theorem advance (u : Word) (i : Nat) : state u (i+1)=CTS.next (state u i) :=
  Chain.plus (p:=target) _ _ 1

theorem trip (b : Block start start u v) : Trip u u.length v := by
  have g := target.pass_spec (target.start u)
  rw [target.source_start] at g
  have e : roots target (target.start u)=Aligned.colours target start u := by
    rw [roots,Target.start,Plan.erase_pack];rfl
  have z : after target (target.start u)=start := by
    rw [Aligned.sourcePhase,Target.start,Plan.erase_pack]
    exact b.1
  have t := Chain.output target (target.start u)
  rw [e,b.2.2] at t
  constructor
  · apply Eq.trans g.1
    change CTS.Config.mk (after target (target.start u)) (target.source
      (target.advance (target.start u))).tape=_
    rw [z,t];rfl
  intro i l a
  have m := g.2.mpr ⟨i,l,a⟩
  rw [Aligned.reports,e] at m
  exact b.2.1 m

theorem Trip.later (h : Trip u k v) (j : Nat) : state u (k+j)=state v j := by
  rw [state,Chain.plus (p:=target),show iterateSource CTS.next _ k=_ from h.1];rfl

theorem Trip.extend (h : Trip u k v) (e : Before v j) : Before u (k+j) := by
  intro i l
  by_cases g : i<k
  · exact h.2 i g
  rw [show i=k+(i-k) by omega,h.later]
  exact e _ (by omega)

theorem Trip.join (h : Trip u k v) (e : Trip v j w) : Trip u (k+j) w :=
  ⟨(h.later j).trans e.1,h.extend e.2⟩

theorem Trip.arrive (h : Trip u k v) (e : First v j) : First u (k+j) :=
  ⟨h.extend e.1,by rw [h.later];exact e.2⟩

theorem Trip.silent (h : Trip u k v) (e : Silent v) : Silent u := by
  intro j
  by_cases g : j<k
  · exact h.2 j g
  rw [show j=k+(j-k) by omega,h.later]
  exact e _

def seed (xs : Data) := paper xs [true]
def atStep (xs : Data) := state (seed xs)
def Ready (xs : Data) := Before (seed xs)

variable {xs : Data} {b : Bool}

theorem Cut.first (e : Cut start u k) : First u k := by
  obtain ⟨_,_,_,rfl,rfl,g⟩ := e
  exact Chain.last target start _ _ g.2.1 g.1

theorem Found.source {n : Nat} (e : Found xs n k b) (u : Word) (q : u.length=n) :
    First (paper xs u) (4*k+1) := by
  induction e generalizing u with
  | now h => exact (triggered h _).first
  | @later xs n k b h _ ih =>
    have z := (trip (moves h u)).arrive (ih (Split.grow u) (by rw [Split.growth,q]))
    rw [paperSize,q,show 4*span xs n+(4*k+1)=4*(span xs n+k)+1 by omega] at z
    exact z

theorem Found.first (e : Found xs 1 k b) : First (seed xs) (4*k+1) :=
  e.source _ rfl

theorem Equal.tied (e : Equal xs) : Tied xs :=
  fun p h => congrArg (·%2) (e p h)

theorem Equal.smaller (e : Equal xs) : Equal (down xs) := by
  intro p h
  obtain ⟨q,l,rfl⟩ := List.mem_map.mp h
  exact congrArg (·/2) (e q l)

theorem Equal.grows (e : Equal xs) (n : Nat) :
    ∃ k≥n,∃ ys v,Trip (seed xs) k (paper ys v) ∧ n<v.length ∧ Equal ys := by
  induction n with
  | zero => exact ⟨0,Nat.zero_le _,xs,[true],⟨rfl,fun _ l => by omega⟩,by decide,e⟩
  | succ n ih =>
    obtain ⟨k,l,ys,v,r,g,f⟩ := ih
    refine ⟨_,?_,_,_,r.join (trip (moves f.tied v)),?_,f.smaller⟩
    · rw [paperSize,span];omega
    rw [Split.growth];omega

theorem Equal.silent (e : Equal xs) : Silent (seed xs) := by
  intro j
  obtain ⟨_,l,_,_,p,_⟩ := e.grows (j+1)
  exact p.2 j (by omega)

theorem Found.diff {n : Nat} (e : Found xs n k b) : ¬Equal xs := by
  induction e with
  | now h =>
    induction h with
    | @now p _ l => exact fun g => l (g.tied p (by simp))
    | later _ _ ih => exact fun g => ih (fun p h => g p (by simp [h]))
  | later _ _ ih => exact fun g => ih g.smaller

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold
