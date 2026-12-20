import Rule30.TrackSpoolSpindleReelRankGrid

/-!
The second complete command uses a grid determined by the fixed
compiler and the input symbol count alone. For this family the two
commands are an expansion and a broadcast with no flagged letter.
-/
namespace Rule30.TrackSpool.Spindle.Reel.Rank
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option maxHeartbeats 4500000
set_option maxRecDepth 4000

variable {α : Type} (a : Track.Alphabet α) (c : Track.Controller α) {w : List α}

theorem localStep (p : w≠[]) (g : ∀x∈w,Good c x) :
    Track.Ready c w ∧ Track.kind c w=.localStep ∧ Track.entry c w=.even ∧
    ∀y∈Track.step c w,quiet c y := by
  have k : Track.kind c w=.localStep := by
    obtain ⟨x,v,rfl⟩ := List.exists_cons_of_ne_nil p
    exact (g x (by simp)).1
  have l : Track.Ready c w := by
    rw [Track.Ready,k]
    exact ⟨p,fun x e => (g x e).1,by simp⟩
  refine ⟨l,k,by simp [Track.entry,k],?_⟩
  rw [Track.step,k]
  intro y d
  obtain ⟨x,r,o⟩ := List.mem_flatMap.mp d
  obtain ⟨_,u,v,f,s,t⟩ := g x r
  rw [f] at o
  simp only [List.mem_cons,List.not_mem_nil,or_false] at o
  rcases o with rfl|rfl <;> assumption

theorem broadcast (p : w≠[]) (g : ∀x∈w,quiet c x) :
    Track.Ready c w ∧ Track.kind c w=.broadcast ∧ Track.entry c w=.even := by
  have k : Track.kind c w=.broadcast := by
    obtain ⟨x,v,rfl⟩ := List.exists_cons_of_ne_nil p
    exact (g x (by simp)).1
  have f : ∀x∈w,¬c.flag x=true := by
    intro x l
    rw [(g x l).2];decide
  have l : Track.Ready c w := by
    rw [Track.Ready,k,Track.count,List.filter_eq_nil_iff.mpr f]
    exact ⟨p,fun x e => (g x e).1,by simp⟩
  exact ⟨l,k,by simp [Track.entry,k,List.any_eq_false.mpr f]⟩

def row (w : List α) :=
  seed (a.program c) (grid a c w.length) (scale a) (scale a) (a.input c w)
def result (w : List α) (i : Nat) :=
  observe (a.program c) (row a c w) (scale a) (scale a) (a.input c w).length i
def represents (v : List α) (y : Switch.Config (a.program c)) :=
  ∃u,a.Represents c v u ∧ y=Switch.source (a.program c) u

theorem commands (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (p : w≠[]) (g : ∀x∈w,Good c x) :
    let n := scale a
    let s := Switch.source (a.program c) (a.input c w)
    (∀i,i≤limit n n → result a c w i=iterateSource CTS.next s (Code.elapsed s i)) ∧
    represents a c (Track.step c w) (result a c w (cost n)) ∧
    represents a c (Track.step c (Track.step c w)) (result a c w (limit n n)) := by
  obtain ⟨h,k,q,u⟩ := localStep c p g
  obtain ⟨v,r,z⟩ := Track.trace c (a.extra c) ne h (Track.initial p)
  rw [q] at r
  have d := z (by rw [k];decide)
  obtain ⟨h',k',q'⟩ := broadcast c d.active u
  obtain ⟨v',r',z'⟩ := Track.trace c (a.extra c) ne h' d
  rw [q'] at r'
  have d' := z' (by rw [k'];decide)
  have t := simulated a c r r'
  have f := expandGrid a c true g r
  dsimp only at t
  rw [f] at t
  exact ⟨t.1,⟨a.raw c v,⟨v,d,rfl⟩,t.2.1⟩,⟨a.raw c v',⟨v',d',rfl⟩,t.2.2⟩⟩

end Rule30.TrackSpool.Spindle.Reel.Rank
