import Rule30.ForwardScoutSearch

/-!
A change of probe that agrees and stays inside the invariant
on valid starts preserves both main reads and all rear contacts.
-/
namespace Rule30.ForwardScout
open ForwardBounce (Desk Search Read Survey Beat Seen State)
open ForwardTandem (Film)

variable {R : Desk → Prop} {H K : Search} {a b c : Desk} {v : Option Bool}
  {i j d : Nat} {L : Film}

structure Transfer (R : Desk → Prop) (H K : Search) : Prop where
  hop : ∀ {a b i}, R a → H a b i → K a b i
  stays : ∀ {a b i}, R a → H a b i → R b

theorem Fits.back (f : Fits L d R) :
    Transfer R (probe L d) (ForwardLocal.probe d) :=
  ⟨fun h => (f.eq h).mp,fun h u => f.step h ((f.eq h).mp u)⟩

theorem Fits.out (f : Fits L d R) :
    Transfer R (ForwardLocal.probe d) (probe L d) :=
  ⟨fun h => (f.eq h).mpr,fun h u => f.step h u⟩

theorem Transfer.read (f : Transfer R H K) (h : R a) (g : Read H a v b) :
    Read K a v b ∧ R b := by
  cases g with
  | one x => exact ⟨.one (f.hop h x),f.stays h x⟩
  | zero x y =>
    have u := f.stays h x
    exact ⟨.zero (f.hop h x) (f.hop u y),f.stays u y⟩
  | empty x y =>
    have u := f.stays h x
    exact ⟨.empty (f.hop h x) (f.hop u y),f.stays u y⟩

theorem Transfer.survey (f : Transfer R H K) (h : R a) (g : Survey H a b) :
    Survey K a b ∧ R b := by
  induction g with
  | last z =>
    obtain ⟨q,u⟩ := f.read h z
    exact ⟨.last q,u⟩
  | step z _ ih =>
    obtain ⟨q,u⟩ := f.read h z
    obtain ⟨r,s⟩ := ih u
    exact ⟨.step q r,s⟩

theorem Transfer.beat (f : Transfer R H K) (h : R a) (g : Beat H a i b) :
    Beat K a i b ∧ R b := by
  induction g with
  | first z =>
    obtain ⟨q,u⟩ := f.survey h z
    exact ⟨.first q,u⟩
  | next _ z ih =>
    obtain ⟨q,u⟩ := ih
    exact ⟨.next q (f.hop u z),f.stays u z⟩

theorem Fits.read (f : Fits L d R) (h : R a) :
    Read (probe L d) a v b ↔ Read (ForwardLocal.probe d) a v b :=
  ⟨fun z => (f.back.read h z).1,fun z => (f.out.read h z).1⟩

theorem Fits.beat (f : Fits L d R) (h : R a) :
    Beat (probe L d) a i b ↔ Beat (ForwardLocal.probe d) a i b :=
  ⟨fun z => (f.back.beat h z).1,fun z => (f.out.beat h z).1⟩

end Rule30.ForwardScout
