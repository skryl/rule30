import Rule30.WatchHeadCanalOctetEffect

/-! The score counts distinct absolute rejection sites. At each
listed site a real raw deletion gives a high decoy, its unique
later repair and everlasting silence on every other single edit. -/
namespace Rule30.SparseTag.Octet
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (lost pulse)
open Cable.Dual.Guard (Silent)
open Cable.Octet (total)
set_option maxRecDepth 4500

def exposed (n : Nat) := (List.range n).filter (present n)

def Witness (n i : Nat) :=
  i<n ∧ ∃z : Bool,
    let w := defect n i z
    let q := clock n w
    let m := cell n (i+1)
    let y := stage n w (i+1)
    w.length=size n ∧ q.P=2^28 ∧ q.tap (address n+1)=ray n ∧
    sample n w (point n)=true ∧ (∀j b v,q.parse (q.row (age n)) j (b::v)=false) ∧
    (∀t,run (physical n w) t 2=pulse t) ∧ ¬Prefix.alarm.eventually (physical n w) ∧
    Cable.Duplex.read y m=(false,true) ∧ y m=true ∧ run y 9 (m-7)=false ∧
    (∀j : Bool,Prefix.alarm.eventually (edited n w (i+1) j) ∧ ∃t,lost (edited n w (i+1) j) t) ∧
    ∀k<count n,k≠i+1 → ∀j : Bool,Silent (edited n w k j) (time n+9*k)

variable (n i : Nat)

theorem identify : i∈exposed n ↔ Witness n i := by
  rw [exposed,List.mem_filter,List.mem_range]
  have e : present n i=true ↔ ∃z,signed n (defect n i z)=true := by
    rw [present,Bool.or_eq_true]
    constructor
    · rintro (h|h)
      · exact ⟨false,h⟩
      exact ⟨true,h⟩
    rintro ⟨z,g⟩
    cases z
    · exact .inl g
    exact .inr g
  rw [e]
  constructor
  · rintro ⟨l,z,v⟩
    have r := veto n i z l
    dsimp only at r
    rw [v] at r
    have g := result n (w:=defect n i z) (.inr ⟨i,l,z,rfl⟩)
    refine ⟨l,z,width n i z (Nat.le_of_lt l),(uniform n _).1,(uniform n _).2,
      (contact n _).trans v,noTape n i z (Nat.le_of_lt l) (q:=clock n _) rfl,
      (allTime n i z l).2.1,fun h => distinct n i z l (g.mp h),r.1,r.2.1,r.2.2,?_,?_⟩
    · intro j
      have h := rescue n i z l j
      exact ⟨h.1.mpr v,h.2.1.mpr v⟩
    exact fun _ h a j => elsewhere n i z l h a j
  rintro ⟨l,z,_,_,_,h,_⟩
  exact ⟨l,z,(contact n _).symm.trans h⟩

theorem cardinality : (exposed n).length=tally n := by
  have e (f : Nat → Bool) (k : Nat) :
      ((List.range k).filter f).length=total (fun i => (f i).toNat) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ,List.filter_append,List.length_append,ih,total]
      cases h : f k <;> simp [h]
  exact e _ _

theorem many : n≤8*(exposed n).length ∧ (exposed n).Nodup ∧
    ∀j,j∈exposed n ↔ Witness n j := by
  rw [cardinality]
  exact ⟨dense n,(List.nodup_range).filter _,identify n⟩

end Rule30.SparseTag.Octet
