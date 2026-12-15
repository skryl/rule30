import Rule30.CompassBellCrestTempoFieldCarryChimeTwin

/-! One fixed pair of exterior periods for both literal branches.
Only input position six enters the finite row. The western
period is obtained existentially here. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
open Pulse (Word)
open Recur
open Recur.Tag (z data pad tail piece guide fill input stage first second begin block bias phase reg blocks)

open Recur.Tag (reports)

def west (a : Int) (p : Nat) (h : 0<p) : Period :=
  ⟨List.ofFn fun j : Fin p => row false (a-1-↑j.val),by rw [List.length_ofFn];exact h⟩

def encode (a : Int) (p : Nat) (h : 0<p) : Encoding where
  left := west a p h
  right := ⟨[false],by decide⟩
  start _ := a
  data w := List.ofFn fun j : Fin (2-a).toNat => row (w[6]?.getD false) (a+↑j.val)

theorem western (a : Int) (p : Nat) (h : 0<p)
    (r : ∀i<a,row false (i-↑p)=row false i) (u : Nat) :
    (west a p h).read u=row false (a-1-↑u) := by
  simp only [west,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases b : u<p
    · rw [Nat.mod_eq_of_lt b]
    rw [Nat.mod_eq_sub_mod (by omega : p≤u),ih _ (by omega),
      show a-1-↑u=a-1-↑(u-p)-↑p by omega,r _ (by omega)]

theorem installed (a : Int) (p : Nat) (h : 0<p) (l : a≤0)
    (r : ∀i<a,row false (i-↑p)=row false i) (s : Bool) :
    (encode a p h).row (tape s)=row s := by
  funext i
  rw [Encoding.row]
  simp only [encode,(literal s).2,Option.getD_some,List.length_ofFn,List.get_eq_getElem,
    List.getElem_ofFn]
  split
  · rw [western _ _ _ r,show a-1-↑(a-i-1).toNat=i by omega,(oneBit s).2 i (by omega)]
  split
  · rw [show a+↑(i-a).toNat=i by omega]
  have g : i>1 := by omega
  have e : row false i=false := (exterior [false]).2 _ g
  rw [(oneBit s).2 i (by omega),e]
  simp [Period.read]

theorem common : ∃E : Encoding,∀s,E.row (tape s)=row s := by
  obtain ⟨a,p,h,r⟩ := (exterior [false]).1
  exact ⟨encode (min a 0) p h,installed (min a 0) p h (by omega)
    (fun i hi => r i (by omega))⟩

theorem twinTest (s : Bool) (n : Nat) :
    reports (row s) (189740+447663*n) ↔ target.marked (go (twin s) (57+64*n)) := by
  rw [reportsTwin,sourceTwin]
  exact (and_iff_left ⟨n,rfl⟩).trans (and_iff_left ⟨n,rfl⟩).symm

theorem encoded :
    ∃E : Encoding,∀s,E.row (tape s)=row s ∧
      ((∃t,reports (E.row (tape s)) t) ↔ Halts CTS.next target.marked (twin s)) := by
  obtain ⟨E,h⟩ := common
  refine ⟨E,fun s => ⟨h s,?_⟩⟩
  rw [h]
  constructor
  · rintro ⟨t,g⟩
    obtain ⟨_,n,rfl⟩ := (reportsTwin s t).mp g
    exact ⟨_,(twinTest s n).mp g⟩
  rintro ⟨i,g⟩
  obtain ⟨_,n,rfl⟩ := (sourceTwin s i).mp g
  exact ⟨_,(twinTest s n).mpr g⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
