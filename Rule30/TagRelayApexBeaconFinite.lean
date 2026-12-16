import Rule30.TagRelayApexBeaconTail

/-! An exact match for each visit to phase five, including the last state after a finite program. The subsequent release into common period-101 stock causes no matches. -/
namespace Rule30.TagRelay.Apex.Beacon
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Fixed (tone baseline)
open Fir (view)
set_option Elab.async false

def Seen (cs : List Command) (i : Nibble) (t : Nat) :=
  ∃u v : List Command,cs=u++v ∧ t=Sequence.size u+2109 ∧ Sequence.eval u i=5

variable {x : Row} {c : Command} {cs : List Command} {i : Nibble} {wide : Bool} {t k : Nat}

theorem origin (l : t<c.cost) : Seen (c::cs) i t ↔ i=5 ∧ t=2109 := by
  constructor
  · rintro ⟨u,v,e,h,b⟩
    cases u with
    | nil => exact ⟨b,h⟩
    | cons d ds =>
      rw [List.cons_append] at e
      cases e
      rw [Sequence.size] at h
      omega
  rintro ⟨rfl,rfl⟩
  exact ⟨[],_,rfl,rfl,rfl⟩

theorem next (l : 2109<c.cost) :
    Seen (c::cs) i (c.cost+t) ↔ Seen cs (c.state i) t := by
  constructor
  · rintro ⟨u,v,e,h,b⟩
    cases u with
    | nil =>
      rw [Sequence.size] at h
      omega
    | cons d ds =>
      rw [List.cons_append] at e
      cases e
      rw [Sequence.size] at h
      exact ⟨_,_,rfl,by omega,b⟩
  rintro ⟨u,v,rfl,h,b⟩
  refine ⟨c::u,v,rfl,?_,b⟩
  rw [Sequence.size,h,Nat.add_assoc]

theorem upcoming (g : Ready x (Sequence.lay cs (Selvedge.finish k)) i)
    (u : k≤spins wide) (h : ∀c,c∈cs → Fits wide c) : Blank x := by
  cases cs with
  | nil => exact (ending (k:=k) g u).blank
  | cons c cs =>
    rw [Sequence.lay] at g
    exact (h c (List.mem_cons_self) g).blank

theorem finite (g : Ready x (Sequence.lay cs (Selvedge.finish k)) i)
    (u : k≤spins wide) (h : ∀c,c∈cs → Fits wide c) (dense : Bool) (t : Nat) :
    found wide dense x t ↔ Seen cs i t := by
  induction cs generalizing x i t with
  | nil =>
    rw [Sequence.lay] at g
    rw [last g u]
    simp [Seen,Sequence.size,Sequence.eval,and_comm]
  | cons c cs ih =>
    rw [Sequence.lay] at g
    have d : ∀q,q∈cs → Fits wide q := fun q e => h _ (List.mem_cons_of_mem _ e)
    have z := h c List.mem_cons_self g
    have r := c.send g
    by_cases a : t<c.cost
    · rw [origin a]
      exact z.exact (upcoming r u d) _ a
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
    rw [shift,next z.length]
    exact ih r d _

theorem installed (g : Selvedge.Installed x cs i) (h : ∀c,c∈cs → Fits true c)
    (dense : Bool) (t : Nat) :
    found true dense x t ↔ Seen cs i t :=
  finite (wide:=true) (k:=Selvedge.adjust cs) (cs:=cs) g (Selvedge.aligned cs).1 h dense t

theorem board (h : ∀c,c∈cs → Fits true c) (dense : Bool) (i : Nibble) (t : Nat) :
    found true dense (Selvedge.board cs i) t ↔ Seen cs i t :=
  installed (Selvedge.initial cs i) h dense t

end Rule30.TagRelay.Apex.Beacon
