import Rule30.WatchHeadCanalSquareDepth
import Rule30.WatchHeadCanalSquareMerge

/-! Even the narrower problem restricted to actual unparsed high
contacts has no regular separator. Every finite automaton fails
on arbitrarily many distinct veto positions at one length. -/
namespace Rule30.SparseTag.Square.Pivot
open Rotor.Front.Pair.Compass.Ring.Peak.Color (Count regular)
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (lost pulse)
set_option maxRecDepth 4500

def decoy (n i : Nat) (z : Bool) :=
  let w := defect n i z
  let q := clock n w
  domain n w ∧ sample n w (point n)=true ∧
  (∀j b v,q.parse (q.row (age n)) j (b::v)=false) ∧
  (∀t,run (code.row w) t 2=pulse t) ∧ ¬Prefix.alarm.eventually (code.row w)

theorem actualDecoy (n i : Nat) (l : i∈exposed n) : ∃z,decoy n i z := by
  obtain ⟨k,z,_,_,_,a,b,c,d,_⟩ := identify n i l
  have p : domain n (defect n i z) := .inl (.inr ⟨i,k,z,rfl⟩)
  refine ⟨z,?_⟩
  dsimp only [decoy]
  rw [installedCode n _ p]
  exact ⟨p,a,b,c,d⟩

theorem lengthwise {S : Type} (s : Count S) (op : S → Bool → S) (B r : Nat) :
    ∃n,8*B≤n ∧ 3*r+1≤Depth.rounds (baseIndex n) ∧
      B≤(exposed n).length ∧ (exposed n).Nodup ∧
      (∀i≤n,∀z,Same op (defect n i z) (intact n)) ∧
      ∀i,i∈exposed n → Witness n i ∧ ∃z,decoy n i z := by
  obtain ⟨n,b,m,h⟩ := collision s op (8*B) (2^r) (Nat.two_pow_pos _)
  have d := divisible n r m
  obtain ⟨a,k,p⟩ := many n
  exact ⟨n,b,by rw [depth];omega,by omega,k,h,fun i u => ⟨p _ u,actualDecoy n i u⟩⟩

theorem impossible {L : Bits → Prop} (B r : Nat)
    (h : ∀n,B≤n → r≤Depth.rounds (baseIndex n) →
      L (intact n) ∧ ∀i<n,∀z,decoy n i z → ¬L (defect n i z)) :
    ¬regular L := by
  rintro ⟨S,⟨s⟩,x,op,flag,w⟩
  obtain ⟨n,a,b,c,_,v,e⟩ := lengthwise s op (B+1) r
  obtain ⟨i,u⟩ := List.exists_mem_of_ne_nil _
    (List.length_pos_iff.mp (show 0<(exposed n).length by omega))
  obtain ⟨g,z,d⟩ := e i u
  have p := h n (by omega) (by omega)
  have f := (w _).mpr p.1
  rw [←v i (Nat.le_of_lt g.1) z x] at f
  exact p.2 i g.1 z d ((w _).mp f)

theorem nonregular :
    ¬regular (fun w => ∃i,lost (code.row w) i) := by
  apply impossible 0 0
  intro n _ _
  constructor
  · rw [installedCode n _ (.inl (.inl rfl)),loss n (.inl (.inl rfl))]
  intro i l z _
  have p : domain n (defect n i z) := .inl (.inr ⟨i,l,z,rfl⟩)
  rw [installedCode n _ p,loss n p]
  exact distinct n i z l

theorem spatial :
    ¬regular (fun w => Prefix.alarm.eventually (code.row w)) := by
  apply impossible 0 0
  intro n _ _
  constructor
  · rw [installedCode n _ (.inl (.inl rfl)),result n (.inl (.inl rfl))]
  exact fun _ _ _ h => h.2.2.2.2

end Rule30.SparseTag.Square.Pivot
