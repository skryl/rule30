import Rule30.WatchVault

/-!
A read has two observable results. The high register first receives
an AND. Five ordinary increments follow. The same register still
holds the answer, and the next stroke writes its complement outside
the two-register prefix.
-/
namespace Rule30.Watched.Control.Motion.Vault

open Store FeedRail
open Twelve.Quarter (Prefix)

def select (b : Bool) := mask b ++ stage 44 15370989546879 0 0 6
def carry := turns 5
def readCode (b : Bool) := select b ++ carry

def viewNumber (b : Bool) : Duet.State := if b then 3 else 1
def answer (b : Bool) : Duet.State := if b then 2 else 0

def changed (q : Prefix) : Prefix :=
  ⟨q.width, q.data.map (fun z => (Duet.alter z)%2^q.width)⟩

def confirms (s : Slot) (b : Bool) (limit : Nat) (q : Prefix) :=
  let v := s.load b
  check limit q.width (fun z => q.data.contains z) (select b)
    ⟨s.pattern.size,[s.pattern.bits]⟩ &&
  decide (42≤q.width) &&
  q.data.all (fun z => z%2^42 == Duet.word (answer v.bit)) &&
  check limit v.pattern.size (· == v.pattern.bits) carry q &&
  (!v.bit || check limit View.low.pattern.size (· == View.low.pattern.bits) carry (changed q))

def Transfer (s : Slot) (b : Bool) :=
  ∀ {x : Nat}, s.pattern.has x →
    let y := result (select b) x
    legal (select b) x=true ∧ Duet.Holds y (answer (s.load b).bit) ∧
    legal carry y=true ∧ (s.load b).pattern.has (result carry y) ∧
    ((s.load b).bit=true → legal carry (Duet.alter y)=true ∧
      View.low.pattern.has (result carry (Duet.alter y)))

theorem transfer {s : Slot} {b : Bool} {limit : Nat} {q : Prefix}
    (a : confirms s b limit q=true) : Transfer s b := by
  intro x h
  simp only [confirms,Bool.and_eq_true,decide_eq_true_eq] at a
  obtain ⟨u,j⟩ := sound (x:=x) (p:=⟨s.pattern.size,[s.pattern.bits]⟩)
    (List.mem_singleton.mpr h) a.1.1.1.1
  have mem : q.has (result (select b) x) := List.contains_iff_mem.mp j
  have r := beq_iff_eq.mp (List.all_eq_true.mp a.1.1.2 _ mem)
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ a.1.1.1.2)] at r
  obtain ⟨v,w⟩ := sound mem a.1.2
  refine ⟨u,r,v,beq_iff_eq.mp w,?_⟩
  intro yes
  have f : (changed q).has (Duet.alter (result (select b) x)) := by
    apply List.mem_map.mpr
    exact ⟨_,mem,(Fifteen.changed rfl 35).symm⟩
  have c := a.2
  rw [yes,Bool.not_true,Bool.false_or] at c
  obtain ⟨d,e⟩ := sound f c
  exact ⟨d,beq_iff_eq.mp e⟩

theorem Transfer.read {s : Slot} {b : Bool} (a : Transfer s b) :
    Effect s.pattern (s.load b).pattern (readCode b) := by
  intro x h
  obtain ⟨u,_,v,w,_⟩ := a h
  obtain ⟨_,_,_,p,q⟩ := join (select b) carry (fun _ => false) x
  rw [readCode,p,q,u,v]
  exact ⟨rfl,w⟩

end Rule30.Watched.Control.Motion.Vault
