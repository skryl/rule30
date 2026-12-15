import Rule30.WatchHeadCanalBarsActive

/-! One common set of veto trials works across all the distinct
positive command indices. A scanner with a prescribed state bound
fails even if it can be selected after seeing the length and flags. -/
namespace Rule30.SparseTag.Square.Bars
open Rotor.Front.Pair.Compass.Ring.Peak.Color (Count regular)
open Rotor.Front.Pair.Compass.Queue.Fast (shape)
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (lost pulse breaks)
open Cable.Dual.Guard (Silent)
open Pivot (domain)
open Cable.Octet (total)
set_option maxRecDepth 4500

def exposed (n b : Nat) := (List.range n).filter (mask n b (b+1))
def levelAt (b B r M : Nat) := Pivot.scale (8^b*B) r M

theorem cardinality (n b : Nat) : (exposed n b).length=tally n (mask n b (b+1)) := by
  have e (f : Nat → Bool) (k : Nat) :
      ((List.range k).filter f).length=total (fun i => (f i).toNat) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ,List.filter_append,List.length_append,ih,total]
      cases h : f k <;> simp [h]
  exact e _ _

theorem many (n b : Nat) : n≤8^(b+1)*(exposed n b).length ∧ (exposed n b).Nodup := by
  rw [cardinality]
  exact ⟨common ..,(List.nodup_range).filter _⟩

def decoy (n : Nat) (xs : Bits) (i : Nat) (z : Bool) :=
  let w := defect n i z
  let q := clock n xs w
  let m := cell n xs.length (i+1)
  let y := board n xs w (i+1)
  let x := (code xs.length).row (input xs w)
  domain n w ∧ valueAt n xs w=true ∧ run x (contact n xs) (point n xs.length)=true ∧
  (∀j b v,q.parse (q.row (epoch n xs)) j (b::v)=false) ∧
  (∀t,run x t 2=pulse t) ∧ ¬Prefix.alarm.eventually x ∧
  Cable.Duplex.read y m=(false,true) ∧ y m=true ∧ run y 9 (m-7)=false ∧
  (∀j : Bool,Prefix.alarm.eventually (edited n xs w (i+1) j) ∧ ∃t,lost (edited n xs w (i+1) j) t) ∧
  ∀k<count n xs,k≠i+1 → ∀j : Bool,Silent (edited n xs w k j) (contact n xs+9*k)

theorem highDecoy (n b i : Nat) (h : i∈exposed n b) :
    i<n ∧ ∀xs,xs.length=b → ∃z,decoy n xs i z := by
  rw [exposed,List.mem_filter,List.mem_range] at h
  refine ⟨h.1,?_⟩
  intro xs e
  subst b
  obtain ⟨z,v⟩ := (show ∃z,valueAt n xs (defect n i z)=true by
    rcases retains n xs.length (highs xs) i h.1 (small xs) h.2 with a|a
    · exact ⟨false,a⟩
    exact ⟨true,a⟩)
  have p : domain n (defect n i z) := .inl (.inr ⟨i,h.1,z,rfl⟩)
  have r := veto n xs i z h.1
  dsimp only at r
  rw [v] at r
  have d := Square.distinct n i z h.1
  refine ⟨z,?_⟩
  dsimp only [decoy]
  rw [installed n xs _ p]
  refine ⟨p,v,(observed n xs _ p).trans v,noTape n xs i z h.1,
    (forever n xs _ p d).2.1,fun f => d ((spatial n xs _ p).mp f),r.1,r.2.1,r.2.2,?_,?_⟩
  · intro j
    have g := rescue n xs i z h.1 j
    exact ⟨g.1.mpr v,g.2.1.mpr v⟩
  exact fun _ a e j => elsewhere n xs i z h.1 a e j

theorem uniformSize (b B r M : Nat) :
    let n := levelAt b B r M
    8^(b+1)*B≤n ∧ 3*r+1≤Depth.rounds (baseIndex n) ∧
      B≤(exposed n b).length ∧ (exposed n b).Nodup ∧
      (∀i,i∈exposed n b → i<n ∧ ∀xs,xs.length=b → ∃z,decoy n xs i z) ∧
      ∀xs (S : Type) (s : Count S) (op : S → Bool → S),s.size≤M →
        ∀i≤n,∀z,Same op (input xs (defect n i z)) (input xs (intact n)) := by
  let n := levelAt b B r M
  obtain ⟨a,d,_,_,_,g⟩ := Pivot.uniformSize (8^b*B) r M
  rw [←Nat.mul_assoc,←Nat.pow_succ'] at a
  obtain ⟨u,v⟩ := many n b
  refine ⟨a,d,Nat.le_of_mul_le_mul_left (Nat.le_trans a u) (by
    exact Nat.pow_pos (by decide : 0<8)),v,highDecoy _ _,?_⟩
  intro xs S s op l i h z
  exact (Same.still (packed xs)).cat (g S s op l i h z)

theorem nonregular (b : Nat) :
    ¬regular (fun w => ∃i,lost ((code b).row w) i) := by
  rintro ⟨S,⟨s⟩,x,op,flag,w⟩
  let n := levelAt b 1 0 s.size
  obtain ⟨_,_,l,_,p,g⟩ := uniformSize b 1 0 s.size
  obtain ⟨i,t⟩ := List.exists_mem_of_ne_nil _
    (List.length_pos_iff.mp (show 0<(exposed n b).length from l))
  obtain ⟨xs,e,_⟩ := realize b b (Nat.le_refl _)
  obtain ⟨z,d⟩ := (p i t).2 xs e
  have a : domain n (intact n) := .inl (.inl rfl)
  have eq := congrArg code e
  dsimp only at w
  have v := (w (input xs (intact n))).mpr (by rw [←eq,installed n xs _ a,loss n xs _ a])
  rw [←g xs S s op (Nat.le_refl _) i (Nat.le_of_lt (p i t).1) z x] at v
  have f := (w _).mp v
  rw [←eq,installed n xs _ d.1,loss n xs _ d.1] at f
  exact Square.distinct n i z (p i t).1 f

theorem positiveEdits (n : Nat) (xs : Bits) :
    let q := clock n xs (intact n)
    q.RawReport (shape program) 3 (indexAt n xs) 0 ∧
    (∀j<indexAt n xs,¬q.RawReport (shape program) 3 j 0) ∧
    q.tap (tapIndex n xs)+↑(contact n xs)=point n xs.length ∧
    q.Mark program.size 3 (q.row (epoch n xs)) ∧
    breaks q.x (stamp n xs) ∧ Silent (cutHead n xs (intact n)) (contact n xs) ∧
    ∀k<count n xs,∀j : Bool,Silent (edited n xs (intact n) k j) (contact n xs+9*k) := by
  have f := generatedFirst n xs
  have g := (positive n xs).2.2.2
  rw [←actual n xs _] at g
  exact ⟨f.1,f.2.1,location ..,f.2.2.2,g,intervention n xs,fun _ l j => essential n xs l j⟩

end Rule30.SparseTag.Square.Bars
