import Rule30.TrackBeaconGuard

/-! At a live high the next six bits are always zero. Together
with the tape length modulo four this gives a small set of possible
terminal record sizes, even in the middle of a raw sweep. -/
namespace Rule30.TrackBeacon
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (cursor)
set_option Elab.async false

def zeros (w : Word) := false::false::false::false::false::false::w

def Spaced : Word → Prop
  | [] => True
  | b::u => (b=true → ∃v,u=zeros v) ∧ Spaced u

theorem Spaced.join {u v : Word} (a : Spaced u) (b : Spaced v) : Spaced (u++v) := by
  induction u with
  | nil => exact b
  | cons c u ih =>
    rw [List.cons_append,Spaced]
    refine ⟨?_,ih a.2⟩
    intro h
    obtain ⟨w,rfl⟩ := a.1 h
    exact ⟨w++v,rfl⟩

theorem spacedStart (w : Word) : Spaced (Weave.input w) := by
  induction w with
  | nil => exact True.intro
  | cons b w ih =>
    rw [Weave.input,List.flatMap_cons]
    have a : Spaced (Weave.letter b) := by cases b <;> simp [Weave.letter,Spaced,zeros]
    exact a.join ih

theorem spacedLong (P : Word) : Spaced (Shape.long P) ∧ ∃v,Shape.long P=false::false::v := by
  induction P with
  | nil => exact ⟨by simp [Shape.long,Spaced],_,rfl⟩
  | cons b P ih =>
    obtain ⟨a,v,h⟩ := ih
    rw [Shape.long,List.flatMap_cons,List.append_assoc,←Shape.long,h]
    rw [h] at a
    simp [Spaced] at a
    cases b <;> simp [Shape.bit,Spaced,zeros,a]

theorem spacedRule (P : Word) (k : Nat) (b : Bool) :
    Spaced (put P k b) ∧ (put P k b).length%4=0 := by
  have all (v : Word) (h : v∈Shape.appendants P) : Spaced v ∧ v.length%4=0 := by
    rw [Shape.fixed] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try simp [Spaced,zeros]
    exact ⟨(spacedLong P).1,by rw [Shape.long_length];omega⟩
  cases b
  · exact ⟨True.intro,rfl⟩
  exact all _ (List.mem_ofFn.mpr ⟨cursor (Shape.table P) k,rfl⟩)

theorem geometry {P w : Word} {k : Nat} (a : Valid P w k) :
    Spaced (queue P w k) ∧ (k+(queue P w k).length)%4=0 := by
  induction k with
  | zero => rw [first];exact ⟨spacedStart w,by rw [Weave.length];omega⟩
  | succ k ih =>
    obtain ⟨g,v⟩ := (valid ..).mp a
    obtain ⟨s,d⟩ := ih g
    obtain ⟨b,u,e⟩ := List.exists_cons_of_ne_nil v
    obtain ⟨f,l⟩ := spacedRule P k b
    rw [e,Spaced] at s
    rw [e,List.length_cons] at d
    rw [step e,List.length_append]
    exact ⟨s.2.join f,by omega⟩

end Rule30.TrackBeacon
