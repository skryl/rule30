import Rule30.CompassBellCrestAlignedTime

/-!
A generation-by-generation simulation. One comparison follows
another at a positive, input-length dependent stride. The detector
uses neither the stride nor knowledge of the current generation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Aligned
open Pulse (Word)
open Plan (Target)
open Ribbon (trigger)

variable {p : Target} {w v : Word} {d i : Nat}

def scene (p : Target) (w : Word) (d : Nat) := run ((code p).row w) (elapsed w d)

theorem Before.next (e : Before p (p.start w) d) (h : ¬p.reports (frame p (p.start w) d)) :
    Before p (p.start w) (d+1) := by
  intro j l
  by_cases u : j=d
  · rw [u];exact h
  exact e _ (by omega)

theorem more (s : p.Frame) (j : Nat) :
    frame p s (j+1)=p.advance (frame p s j) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih => exact ih _

theorem now (a : Fits p) (e : Before p (p.start w) d)
    (h : p.reports (frame p (p.start w) d)) :
    ∃ t<stride w, trigger.fires (run (scene p w d) t) := by
  obtain ⟨i,_,l,b,q,_⟩ := interval a ⟨e,h⟩
  rw [elapsed,Nat.mul_succ] at b
  refine ⟨11+286*i-elapsed w d,by unfold elapsed at l ⊢;omega,?_⟩
  rw [scene,←run_add,Nat.add_sub_of_le (by omega)]
  exact q.1

def sim (a : Fits p) : Simulation p.advance p.reports trigger where
  Rel s x := ∃ w d, Before p (p.start w) d ∧ s=frame p (p.start w) d ∧ x=scene p w d
  finish := by
    rintro _ _ ⟨w,d,e,rfl,rfl⟩ h
    obtain ⟨t,_,g⟩ := now a e h
    exact ⟨t,g⟩
  advance := by
    rintro _ _ ⟨w,d,e,rfl,rfl⟩ h
    refine ⟨stride w,positive w,⟨w,d+1,e.next h,(more ..).symm,?_⟩,?_⟩
    · rw [scene,scene,←run_add,elapsed,elapsed,Nat.mul_succ]
    intro j l
    rw [scene,←run_add]
    exact (clear a (e.next h) _ (by unfold elapsed;rw [Nat.mul_succ];omega)).1

theorem initial (a : Fits p) (w : Word) : (sim a).Rel (p.start w) ((code p).row w) :=
  ⟨w,0,fun _ l => by omega,rfl,by rw [scene,elapsed,Nat.mul_zero];rfl⟩

theorem archivedUnique (h : archive w=archive v) : w=v := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons => contradiction
  | cons b w ih =>
    cases v with
    | nil => contradiction
    | cons c v =>
      simp only [archive,List.cons.injEq] at h
      rw [h.1,ih h.2.2.2]

private theorem erasePrefix {u t : Word}
    (l : u.length=t.length) (h : image u w=image t v) : w=v := by
  induction u generalizing t with
  | nil =>
    cases t with
    | nil => exact archivedUnique h
    | cons => contradiction
  | cons b u ih =>
    cases t with
    | nil => contradiction
    | cons c t =>
      simp only [image,List.cons.injEq] at h
      exact ih (by simpa using l) h.2.2.2

theorem uniqueAddress (h : address p w=address p v) : w=v := by
  have z := congrArg List.length h
  simp only [address,size,layoutSize] at z
  have e : w.length=v.length := by
    rcases Nat.lt_trichotomy w.length v.length with l|l|l
    · have := Nat.mul_le_mul_right p.prog.size (Nat.le_of_lt l);omega
    · exact l
    have := Nat.mul_le_mul_right p.prog.size (Nat.le_of_lt l);omega
  exact erasePrefix (by rw [layoutSize,layoutSize,e]) h

theorem current (a : Fits p) (e : Before p (p.start w) d) :
    Ribbon.Live (address p w) (elapsed w d) := by
  intro t l
  have h := (clear a e t l).2
  rw [Relay.literal,encoded,Ribbon.encoded] at h
  exact h

theorem functional {a : Fits p} {s r x} (b : (sim a).Rel s x) (c : (sim a).Rel r x) : s=r := by
  obtain ⟨w,d,h,rfl,u⟩ := b
  obtain ⟨v,j,g,rfl,f⟩ := c
  have y := u.symm.trans f
  rw [scene,scene,encoded,encoded,Ribbon.encoded,Ribbon.encoded] at y
  obtain ⟨z,k⟩ := Ribbon.uniqueRow (current a h) (current a g) y
  obtain rfl := uniqueAddress z
  rcases Nat.lt_trichotomy d j with l|l|l
  · exact False.elim ((Nat.ne_of_lt (ordered w l)) k)
  · rw [l]
  exact False.elim ((Nat.ne_of_lt (ordered w l)) k.symm)

theorem localized (a : Fits p) (w : Word) :
    trigger.eventually ((code p).row w) ↔
      Halts CTS.next p.marked (CTS.initial p.prog w) := by
  rw [←p.source_start,p.reach_iff]
  exact ((sim a).correct (initial a w)).symm

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Aligned
