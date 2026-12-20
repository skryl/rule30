import Rule30.TrackSpoolSpindleDuetSource
import Rule30.TrackSpoolSpindleReelRankFixed

/-!
Arbitrary streams of pairs drive both subsequent controller commands.
The template depends on the compiler, symbol count and clock count.
No row is updated by the observer.
-/
namespace Rule30.TrackSpool.Spindle.Duet
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
set_option maxHeartbeats 5100000
set_option maxRecDepth 4500

def encode (k : Nat) (b : Bool) : Operands := (true,pulse true (!b) k)

theorem recover (k : Nat) (b : Bool) : value k (encode k b)=b := by
  by_cases e : k%2=0
  · rw [show k=2*(k/2) by omega,value,encode]
    simp only [(up _ _).1]
    cases b <;> rfl
  rw [show k=2*(k/2)+1 by omega,value,encode]
  simp only [(up _ _).2]
  cases b <;> rfl

theorem recoverWord (k : Nat) (w : Word) : inputWord k (w.map (encode k))=w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change value k (encode k b)::inputWord k (w.map (encode k))=b::w
    rw [recover,ih]

def seed (P : Word) (ns : List Nat) (n t k : Nat) (u : List Operands) :=
  bank P n k (Reel.Rank.plan P ns n t) u
def sample (P : Word) (ns : List Nat) (n t k : Nat) (u : List Operands) (i : Nat) :=
  let D := Reel.Rank.plan P ns n t
  Reel.Rank.observe P (frame (seed P ns n t k u) (elapsed k)) n t u.length i (scale D k)

theorem runTwo {P w : Word} {ns : List Nat} {n t k : Nat} {u : List Operands}
    (v : Reel.Rank.Valid P w ns n t) (e : inputWord k u=w) (i : Nat)
    (l : i≤Reel.Rank.limit n t) :
    let c := Switch.source P w
    sample P ns n t k u i=iterateSource CTS.next c (Code.elapsed c i) := by
  have f := fired P n k (Reel.Rank.plan P ns n t) u
  rw [e] at f
  have g := Reel.Rank.through f v l
  rw [show w.length=u.length by rw [←e,inputWord,List.length_map]] at g
  exact g

theorem valid {α : Type} (a : Track.Alphabet α) (c : Track.Controller α) {w : List α}
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[]) (p : w≠[]) (g : ∀x∈w,Reel.Rank.Good c x) :
    Reel.Rank.Valid (a.program c) (a.input c w) (Reel.Rank.grid a c w.length)
      (Reel.Rank.scale a) (Reel.Rank.scale a) := by
  obtain ⟨h,k,q,u⟩ := Reel.Rank.localStep c p g
  obtain ⟨v,r,z⟩ := Track.trace c (a.extra c) ne h (Track.initial p)
  rw [q] at r
  have d := z (by rw [k];decide)
  obtain ⟨h',_,q'⟩ := Reel.Rank.broadcast c d.active u
  obtain ⟨v',r',_⟩ := Track.trace c (a.extra c) ne h' d
  rw [q'] at r'
  have f := Reel.Rank.valid a c r r'
  rw [Reel.Rank.expandGrid a c true g r] at f
  exact f

end Rule30.TrackSpool.Spindle.Duet
