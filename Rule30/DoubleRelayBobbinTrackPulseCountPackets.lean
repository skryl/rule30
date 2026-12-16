import Rule30.DoubleRelayBobbinTrackPulseCountHalt

/-! Measure service time in units of the emitted sixteen-bit blocks.
Exactly one slot per packet is active. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
open Slot (Pair Stock)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def chunk (q : Pair) : List (Option Pair) := if q.2 then [some q,none] else [some q]
def layout (w : List Pair) := w.flatMap chunk
def slots (w : List Pair) := (layout w).length
def stock (w : List Pair) : Stock := fun i => (layout w)[i]?.join

theorem width (q : Pair) : (chunk q).length=1+q.2.toNat ∧
    (born q).length=16*(1+q.2.toNat) := by
  rcases q with ⟨a,b⟩
  cases a <;> cases b <;> exact ⟨rfl,rfl⟩

theorem size (w : List Pair) : (input w).length=16*(w.length+1) ∧
    (w.flatMap born).length=16*slots w := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons p w ih =>
    have l : input (p::w)=record p++input w := by simp [input]
    rw [l,List.length_append,ih.1,List.length_cons,List.flatMap_cons,
      List.length_append,ih.2,(width p).2,show (record p).length=16 by rfl]
    unfold slots layout
    rw [List.flatMap_cons,List.length_append,(width p).1]
    omega

theorem taller (u : List Pair) (q : Pair) :
    slots (u++[q])=slots u+1+q.2.toNat := by
  unfold slots layout
  rw [List.flatMap_append,List.length_append,show [q].flatMap chunk=chunk q by simp,
    (width q).1,Nat.add_assoc]

theorem here (u : List Pair) (q : Pair) (v : List Pair) :
    stock (u++q::v) (slots u)=some q := by
  unfold stock slots layout
  rw [List.flatMap_append,List.flatMap_cons,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  cases e : q.2 <;> simp [chunk,e]

theorem whereAt (w : List Pair) (i : Nat) (q : Pair) :
    stock w i=some q ↔ ∃u v,w=u++q::v ∧ i=slots u := by
  constructor
  · induction w generalizing i with
    | nil => simp [stock,layout]
    | cons p w ih =>
      intro h
      by_cases e : i<(chunk p).length
      · rw [stock,layout,List.flatMap_cons,List.getElem?_append_left e] at h
        have b := (width p).1
        have z : i=0 ∧ p=q := by
          cases f : p.2
          · have s : i=0 := by rw [f] at b;change _=1+0 at b;omega
            simp [s,chunk,f] at h
            exact ⟨s,h⟩
          rw [f] at b
          change _=1+1 at b
          have s : i=0 ∨ i=1 := by omega
          rcases s with rfl|rfl <;> simp [chunk,f] at h
          exact ⟨rfl,h⟩
        exact ⟨[],w,by rw [z.2];rfl,z.1⟩
      rw [stock,layout,List.flatMap_cons,List.getElem?_append_right (by omega)] at h
      obtain ⟨u,v,l,r⟩ := ih (i-(chunk p).length) h
      refine ⟨p::u,v,by rw [l];rfl,?_⟩
      unfold slots layout at *
      rw [List.flatMap_cons,List.length_append]
      omega
  rintro ⟨u,v,rfl,rfl⟩
  exact here _ _ _

theorem finished (w : List Pair) (i : Nat) (l : slots w≤i) : stock w i=none := by
  rw [stock,List.getElem?_eq_none l];rfl

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
