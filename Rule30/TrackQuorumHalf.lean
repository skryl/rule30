import Rule30.TrackQuorumLag
import Rule30.TrackLyricMagnitude

/-! Initial universal CM encodings share all cells up to the
first half of the shorter pointer array. Quantify the resulting lag
for the standard Track.Fixed compiler. -/
namespace Rule30.TrackQuorum.Half
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track (Alphabet Controller Sym)
open Weave.Counter.Small (shrink)
open TrackLyric.Half (plain start rank)
open scoped List
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

def segment {α : Type} (a : Alphabet α) (c : Controller α) (w : List α) :=
  a.raw c (Track.mark true w)

theorem extendsSegment {α : Type} (a : Alphabet α) (c : Controller α) (w v : List α)
    (l : 0<w.length) : segment a c w <+: a.input c (w++v) := by
  cases w with
  | nil => contradiction
  | cons b w =>
    rw [Alphabet.input,segment,Alphabet.raw,Alphabet.raw]
    simp only [List.cons_append,Track.mark,List.map_append,Alphabet.tape,List.flatMap_cons,
      List.flatMap_append,List.append_assoc]
    refine ⟨a.raw c (v.map (Sym.cell false) ++ [.last]),?_⟩
    simp only [Alphabet.raw,Alphabet.tape,List.flatMap_append,List.flatMap_cons,List.append_assoc]

theorem size {α : Type} (a : Alphabet α) (c : Controller α) (w : List α) :
    w.length*((a.program c).length+16*a.B)≤(segment a c w).length := by
  have h := a.tape_length_ge c (a.program c) (Track.mark true w)
    (by cases w <;> simp [Track.mark])
  rw [show (Track.mark true w).length=w.length by cases w <;> simp [Track.mark]] at h
  exact h

def stem (n : Nat) := Weave.input (segment (Weave.Counter.Small.symbols Universal.size)
  (Weave.Counter.Small.machine Universal.program) ((Weave.Index.array n plain).map shrink))
def tape (p : Two.CM.Table) (x y : Nat) :=
  Track.Fixed.input (Two.CM.program p) (Two.CM.start p ⟨0,x,y⟩)
def board (p : Two.CM.Table) (x y : Nat) := Track.Fixed.encoding.row (tape p x y)

theorem common (p : Two.CM.Table) (x y n : Nat) (a : 0<n) (l : n≤2^rank p x y) :
    stem n <+: tape p x y := by
  change _ <+: Weave.input (Track.Binary.word Universal.program (start p x y))
  have e : Weave.Counter.level (start p x y)=rank p x y := by
    rw [Weave.Counter.level,show (start p x y).y=0 from rfl,Nat.max_zero];rfl
  obtain ⟨v,h⟩ := TrackLyric.Half.lower p x y l
  rw [Track.Binary.word,Weave.Counter.Small.input,Weave.Counter.compact,e,←h,List.map_append]
  obtain ⟨u,b⟩ := extendsSegment (Weave.Counter.Small.symbols Universal.size)
    (Weave.Counter.Small.machine Universal.program) ((Weave.Index.array n plain).map shrink)
    (v.map shrink) (by rw [List.length_map,Weave.Index.array_length];omega)
  rw [←b,joined]
  exact List.prefix_append _ _

theorem length (n : Nat) : n*28147498744807424≤(stem n).length := by
  have h := size (Weave.Counter.Small.symbols Universal.size)
    (Weave.Counter.Small.machine Universal.program) ((Weave.Index.array n plain).map shrink)
  rw [List.length_map,Weave.Index.array_length,Universal.binary_base,
    show (Weave.Counter.Small.symbols Universal.size).program
      (Weave.Counter.Small.machine Universal.program)=Track.Binary.payload Universal.program from rfl,
    Universal.binary_payload] at h
  rw [stem,Weave.length]
  omega

end Rule30.TrackQuorum.Half
