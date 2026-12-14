import Rule30.TransitRippleBranch

/-!
A command at the controller and each successive crossing choose an
operation on a complete unbounded suffix. Access is an observation
of actual probes in the spacetime diagram. It is not an extra input.
A new launch may occur before a long scan has finished.
-/
namespace Rule30.Transit.Ripple
open Ruler (frame)
open HeadContact (Train probe write Reaches)

def openTo (x : Row) (d : Nat) :=
  (List.range d).all (fun j => decide (j=0) || !probe x 15 j)

def visit (x : Row) (i : Nat) :=
  let q := observe x
  q.active && openTo x (q.rail.distance i)

def written (x : Row) (i : Nat) := write x 15 ((observe x).rail.distance i)

theorem openTo.iff (x : Row) (d : Nat) : openTo x d=true ↔ Reaches x 15 d := by
  simp only [openTo,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq,
    Bool.not_eq_true']
  constructor
  · intro h j p l
    exact (h j l).resolve_left (by omega)
  intro r j lo
  by_cases eq : j=0
  · exact Or.inl eq
  exact Or.inr (r j (by omega) lo)

namespace State
variable (s : State) (i : Nat)

theorem visited :
    visit s.encode i=true ↔ s.q.active=true ∧ 2^i ∣ s.y+1 := by
  simp only [visit,s.ready.observe,Bool.and_eq_true,openTo.iff]
  refine and_congr_right fun h => ?_
  rw [s.aligned h]
  exact s.q.rail.scheduled _ _

theorem access (v : visit s.encode i=true) :
    ∃ k, 0<k ∧ s.y+1=2^i*k ∧ s.encode=Level.launch s.q.rail i k := by
  obtain ⟨a,k,d⟩ := (s.visited i).mp v
  have p : 0<k := by
    by_cases z : k=0
    · simp [z] at d
    omega
  exact ⟨k,p,d,by rw [s.aligned a,Train.install,d,Level.launch]⟩

/-- The literal write at each visited address is the selector
for the following one. This holds on every launch, including holds. -/
theorem select :
    visit s.encode (i+1)=(visit s.encode i && written s.encode i) := by
  by_cases v : visit s.encode i=true
  · obtain ⟨k,_,d,e⟩ := s.access i v
    rw [v,Bool.true_and]
    have h := ((s.visited i).mp v).1
    apply Bool.eq_iff_iff.mpr
    rw [s.visited,and_iff_right h,d,written,s.ready.observe,e]
    have a := Level.route s.q.rail i k
    rw [Level.accesses,Level.launch,s.q.rail.scheduled] at a
    exact a
  have z : ¬visit s.encode (i+1)=true := by
    intro h
    obtain ⟨a,b⟩ := (s.visited _).mp h
    exact v ((s.visited _).mpr
      ⟨a,Nat.dvd_trans (Nat.pow_dvd_pow _ (Nat.le_succ _)) b⟩)
  simp [v,z]

/-- All suffixes are accounted for. A skipped suffix retains its
whole logical value. A visited suffix is incremented by one. -/
theorem suffix :
    s.next.y/2^i=s.y/2^i+(visit s.encode i).toNat := by
  change (s.y+s.q.active.toNat)/2^i=_
  rw [Bool.toNat]
  cases a : s.q.active with
  | false =>
    have z : ¬visit s.encode i=true := by rw [s.visited,a];simp
    simp [z]
  | true =>
    change (s.y+1)/2^i=_
    rw [Nat.succ_div]
    by_cases h : 2^i∣s.y+1
    · rw [if_pos h,(s.visited i).mpr ⟨a,h⟩];rfl
    have z : ¬visit s.encode i=true := by rw [s.visited];simp [h]
    simp [h,z]

theorem conditional (v : visit s.encode i=true) :
    s.next.y/2^(i+1)=s.y/2^(i+1)+(written s.encode i).toNat := by
  rw [s.suffix,s.select,v,Bool.true_and]

end State
end Rule30.Transit.Ripple
