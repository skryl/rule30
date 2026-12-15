import Rule30.WatchHeadCanalOffsetTiming

/-! One site for all dates. For each of many distinct rejection
positions there is a fixed high decoy working at every date.
Even nonuniform finite scanners given the dates and lengths cannot
separate the marked inputs from these decoys with bounded states. -/
namespace Rule30.SparseTag.Square.Offset
open Rotor.Front.Pair.Compass.Ring.Peak.Color (Count regular)
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (pulse lost breaks)
open Cable.Dual.Guard (Silent)
open Pivot (domain exposed scale)
set_option maxRecDepth 4500

def decoy (n : Nat) (xs : Bits) (i : Nat) (z : Bool) :=
  let w := defect n i z
  let q := clock n xs w
  let m := Pivot.cell n (i+1)
  let y := stage n xs w (i+1)
  let x := code.row (put n xs w)
  domain n w ∧ run x (contact n xs) (Pivot.point n)=true ∧
  (∀j b v,q.parse (q.row (ageAt n xs)) j (b::v)=false) ∧
  (∀t,run x t 2=pulse t) ∧ ¬Prefix.alarm.eventually x ∧
  Cable.Duplex.read y m=(false,true) ∧ y m=true ∧ run y 9 (m-7)=false ∧
  (∀j : Bool,Prefix.alarm.eventually (edited n xs w (i+1) j) ∧ ∃t,lost (edited n xs w (i+1) j) t) ∧
  ∀k<count n,k≠i+1 → ∀j : Bool,Silent (edited n xs w k j) (contact n xs+9*k)

theorem highDecoy (n i : Nat) (h : i∈exposed n) :
    i<n ∧ ∃z,∀xs,xs.length=armSize n → decoy n xs i z := by
  obtain ⟨l,z,_,_,_,a,b,_,_,r,u,v,j,k⟩ := Pivot.identify n i h
  refine ⟨l,z,?_⟩
  intro xs e
  have p : domain n (defect n i z) := .inl (.inr ⟨i,l,z,rfl⟩)
  dsimp only [decoy]
  rw [installed n xs _ e p,sample n xs _ e,stageEq n xs _ e]
  refine ⟨p,a,?_,(forever n xs _ e p (distinct n i z l)).2.1,
    fun f => distinct n i z l ((spatial n xs _ e p).mp f),r,u,v,?_,?_⟩
  · exact fun t c d => (parsedAt n xs _ e p t _).trans (b t c d)
  · intro c
    rw [editedEq n xs _ e]
    exact j c
  exact fun _ s d c => elsewhere n xs e i z l s d c

theorem sameHistory (n i : Nat) (z : Bool) (l : i<n)
    (h : Pivot.signal n (defect n i z)=true)
    (xs : Bits) (a : xs.length=armSize n) (ys : Bits) (b : ys.length=armSize n) :
    (∀k<i+1,let m := Pivot.cell n k
              let x := stage n xs (intact n) k
              let y := stage n ys (defect n i z) k
              x m=true ∧ y m=true ∧ ∀j,m-18≤j → j≤m → x j=y j) ∧
    ∀j≤Pivot.cell n (i+1),
      edited n ys (defect n i z) (i+1) false j=stage n xs (intact n) (i+1) j := by
  constructor
  · intro k s
    rw [stageEq n xs _ a,stageEq n ys _ b]
    exact Pivot.prior n i z l h k s
  rw [editedEq n ys _ b,stageEq n xs _ a]
  exact Pivot.single n i z l h

theorem uniformSize (B r M : Nat) :
    let n := scale B r M
    8*B≤n ∧ 3*r+1≤Depth.rounds (baseIndex n) ∧
      B≤(exposed n).length ∧ (exposed n).Nodup ∧
      (∀i,i∈exposed n → i<n ∧ ∃z,∀xs,xs.length=armSize n → decoy n xs i z) ∧
      ∀xs (S : Type) (s : Count S) (op : S → Bool → S),s.size≤M →
        ∀i≤n,∀z,Same op (put n xs (defect n i z)) (put n xs (intact n)) := by
  obtain ⟨a,b,c,d,_⟩ := Pivot.uniformSize B r M
  exact ⟨a,b,c,d,highDecoy _,fun xs _ => uniform B r M xs⟩

theorem impossible {L : Bits → Prop} (B r : Nat)
    (h : ∀n,B≤n → r≤Depth.rounds (baseIndex n) →
      ∃xs,xs.length=armSize n ∧ L (put n xs (intact n)) ∧
        ∀i<n,∀z,decoy n xs i z → ¬L (put n xs (defect n i z))) :
    ¬regular L := by
  rintro ⟨S,⟨s⟩,x,op,flag,w⟩
  obtain ⟨a,b,c,_,u,v⟩ := uniformSize (B+1) r s.size
  let n := scale (B+1) r s.size
  obtain ⟨i,t⟩ := List.exists_mem_of_ne_nil _
    (List.length_pos_iff.mp (show 0<(exposed n).length by unfold n;omega))
  obtain ⟨l,z,p⟩ := u i t
  obtain ⟨xs,e,g,d⟩ := h n (by unfold n;omega) (by unfold n;omega)
  have f := (w _).mpr g
  rw [←v xs S s op (Nat.le_refl _) i (Nat.le_of_lt l) z x] at f
  exact d i l z (p xs e) ((w _).mp f)

theorem nonregular : ¬regular (fun w => ∃t,lost (code.row w) t) := by
  apply impossible 0 0
  intro n _ _
  let xs := List.replicate (armSize n) true
  have a : xs.length=armSize n := List.length_replicate
  have p : domain n (intact n) := .inl (.inl rfl)
  refine ⟨xs,a,?_,?_⟩
  · rw [installed n xs _ a p,loss n xs _ a p]
  intro i l z d
  rw [installed n xs _ a d.1,loss n xs _ a d.1]
  exact distinct n i z l

end Rule30.SparseTag.Square.Offset
