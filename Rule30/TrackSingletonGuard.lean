import Rule30.DoubleRelayBobbinTrackThree
import Rule30.TrackBeaconTwo
import Rule30.WatchHeadCanalWelcomeResult

/-! Every occupied raw slot carrying a one has six actual zeros
behind it. Every remaining short high is therefore a singleton. -/
namespace Rule30.TrackSingleton
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open TrackBeacon (Word queue)

def pad (n : Nat) : Word := List.replicate n false

def Guard : Word → Prop
  | [] => True
  | b::v => (b=true → ∃s,v=pad 6++s) ∧ Guard v

theorem Guard.join {u v : Word} (a : Guard u) (b : Guard v) : Guard (u++v) := by
  induction u with
  | nil => exact b
  | cons c u ih =>
    rw [List.cons_append,Guard]
    refine ⟨fun h => ?_,ih a.2⟩
    obtain ⟨s,rfl⟩ := a.1 h
    exact ⟨s++v,List.append_assoc ..⟩

theorem Guard.long (P : Word) :
    Guard (Shape.long P) ∧ ∃s,Shape.long P=false::false::s := by
  induction P with
  | nil =>
    exact ⟨by simp [Shape.long,Guard],_,rfl⟩
  | cons b P ih =>
    obtain ⟨g,s,e⟩ := ih
    have a : Shape.long (b::P)=Shape.bit b++Shape.long P := by
      rw [Shape.long,List.flatMap_cons,List.append_assoc];rfl
    rw [a,e]
    rw [e] at g
    refine ⟨?_,by cases b <;> exact ⟨_,rfl⟩⟩
    cases b <;> simp [Shape.bit,Guard] at g ⊢
    · exact ⟨⟨false::s,rfl⟩,g⟩
    exact ⟨⟨s,rfl⟩,g⟩

theorem Guard.rule (P : Word) (k : Nat) :
    Guard (HiddenTile.Ivy.Fifo.table (Shape.table P) k) ∧
      (HiddenTile.Ivy.Fifo.table (Shape.table P) k).length%4=0 := by
  have a (v : Word) (e : v∈Shape.appendants P) : Guard v ∧ v.length%4=0 := by
    rw [Shape.fixed] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first
      | exact ⟨(long P).1,by rw [Shape.long_length];omega⟩
      | simp [Guard];exact ⟨_,rfl⟩
      | simp [Guard]
  exact a _ (List.mem_ofFn.mpr ⟨HiddenTile.Ivy.Fifo.cursor (Shape.table P) k,rfl⟩)

theorem Guard.entered (w : Word) : Guard (Weave.input w) := by
  induction w with
  | nil => trivial
  | cons b w ih =>
    apply Guard.join (u:=Weave.letter b) _ ih
    cases b <;> simp [Weave.letter,Guard] <;> exact ⟨_,rfl⟩

theorem guarded (P w : Word) (k : Nat) :
    Guard (queue P w k) ∧ (queue P w k≠[] → (k+(queue P w k).length)%4=0) := by
  induction k with
  | zero =>
    rw [TrackBeacon.first]
    exact ⟨Guard.entered w,fun _ => by rw [Weave.length];omega⟩
  | succ k ih =>
    rw [queue,HiddenTile.Ivy.Fifo.tick,←queue]
    cases e : queue P w k with
    | nil => exact ⟨True.intro,fun h => False.elim (h rfl)⟩
    | cons b u =>
      rw [e] at ih
      have l := ih.2 (by simp)
      rw [List.length_cons] at l
      obtain ⟨a,h⟩ := Guard.rule P k
      rw [HiddenTile.Ivy.Fifo.takeOne]
      split
      · exact ⟨ih.1.2.join a,fun _ => by rw [List.length_append];omega⟩
      exact ⟨ih.1.2,fun _ => by omega⟩

theorem Guard.rest {a u : Word} (e : Guard (a++u)) : Guard u := by
  induction a with
  | nil => exact e
  | cons b a ih => exact ih e.2

theorem Guard.short {v : Word} (h : Guard v) (b : v.length≤6) : v=pad v.length := by
  induction v with
  | nil => rfl
  | cons c v ih =>
    rw [List.length_cons] at b
    cases c
    · rw [List.length_cons,pad,List.replicate_succ]
      exact congrArg (false::·) (ih h.2 (by omega))
    obtain ⟨s,e⟩ := h.1 rfl
    rw [e,List.length_append,show (pad 6).length=6 by rfl] at b
    omega

theorem Guard.single {u : Word} (h : Guard (true::u)) (b : u.length≤9) :
    u=pad u.length := by
  obtain ⟨s,e⟩ := h.1 rfl
  have g := h.2
  rw [e] at g b ⊢
  rw [List.length_append,show (pad 6).length=6 by rfl] at b ⊢
  have p := (Guard.rest g).short (by omega)
  exact (congrArg (pad 6++·) p).trans List.replicate_append_replicate

end Rule30.TrackSingleton
