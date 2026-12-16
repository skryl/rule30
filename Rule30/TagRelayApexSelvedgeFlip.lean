import Rule30.TagRelayApexSelvedgeFlipTrace
import Rule30.TagRelayApexBeaconFinite

/-!
The original detector reads the one-edit orbit through the transition
to the altered phase and through the entire terminal release. It tests
every start, including those spanning the physical change.
-/
namespace Rule30.TagRelay.Apex.Selvedge.Flip
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Beacon (Seen Fits found)
set_option Elab.async false

def test (dense : Bool) (q : Nat → Row) (t : Nat) :=
  ∀j,j<Beacon.width true → Beacon.needed true dense j → q (t+j) sensor=Beacon.word j

variable {pre post : List Command} {k t : Nat} {x : Row} {i : Nibble}

theorem beforeReturn (g : Installed x (plan pre k post) i)
    (h : ∀c,c∈post → Fits true c) (dense : Bool) (l : t<boundary pre k) :
    test dense (trial x pre k) t ↔ found true dense x t := by
  by_cases e : t+5242≤boundary pre k+884
  · constructor
    · intro a j d z
      rw [←preserved g (by change j<5242 at d;omega),a j d z]
    · intro a j d z
      rw [preserved g (by change j<5242 at d;omega),a j d z]
  have q : ∀j,22≤j → j≤422 → run x (boundary pre k+j) sensor=false := by
    intro j u r
    rw [run_add]
    exact Beacon.upcoming (cs:=post) (k:=adjust (plan pre k post)) (original g)
      (aligned _).1 h j u r
  have z : boundary pre k≤t+Beacon.distanceMax true := by
    change boundary pre k≤t+5218
    omega
  constructor
  · intro a
    obtain ⟨j,v,s,d⟩ := Beacon.cover true (boundary pre k-t) (by omega) (by omega)
    have b := Beacon.high _ _ v
    have w := (a _ b.1 (Or.inr (Or.inr v))).trans b.2
    rw [preserved g (by omega),show t+j=boundary pre k+(t+j-boundary pre k) by omega,
      q _ (by omega) (by omega)] at w
    contradiction
  · exact fun u => False.elim (Beacon.gap u l z q)

theorem afterReturn (g : Installed x (plan pre k post) i)
    (h : ∀c,c∈post → Fits true c) (dense : Bool) (t : Nat) :
    test dense (trial x pre k) (boundary pre k+t) ↔ Seen post (changed pre k i) t := by
  rw [←Beacon.finite (wide:=true) (k:=adjust (plan pre k post)) (cs:=post) (renewed g)
    (aligned _).1 h dense t]
  simp only [test,found,Nat.add_assoc,suffix]

theorem detected (g : Installed x (plan pre k post) i)
    (h : ∀c,c∈plan pre k post → Fits true c) (dense : Bool) (t : Nat) :
    test dense (trial x pre k) t ↔
      if t<boundary pre k then Seen (plan pre k post) i t
      else Seen post (changed pre k i) (t-boundary pre k) := by
  have a : ∀c,c∈post → Fits true c :=
    fun c l => h c (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ l)))
  split
  · exact (beforeReturn g a _ ‹_›).trans (Beacon.installed g h _ _)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show boundary pre k≤t by omega)
  rw [Nat.add_sub_cancel_left]
  exact afterReturn g a _ _

theorem encoded (label : List Bool → Nibble)
    (h : ∀c,c∈plan pre k post → Fits true c) (w : List Bool) (dense : Bool) (t : Nat) :
    test dense (trial ((encode (fun _ => plan pre k post) label).row w) pre k) t ↔
      if t<boundary pre k then Seen (plan pre k post) (label w) t
      else Seen post (changed pre k (label w)) (t-boundary pre k) :=
  detected (Selvedge.encoded (fun _ => plan pre k post) label w) h dense _

end Rule30.TagRelay.Apex.Selvedge.Flip
