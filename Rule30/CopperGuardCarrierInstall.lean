import Rule30.CopperGuardCarrierPort

/-!
Finite flag and data streams on fixed periodic backgrounds.
A legal contact needs just 18 prescribed sites beside the data pin.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Carrier
open Ruler (frame)
open Packet (Has)

theorem pins : ∀ a b c d : Bool, ∀ i : Fin 19,
    (port a).testBit i.val=
      if i.val≤13 then bit (a,b) 0 (13-i.val) else bit (c,d) 0 (61-i.val) := by
  decide +kernel

theorem contact (f : Stream) (n : Nat) :
    Has (run (sheet f 0) (48*n)) (-13) 19 (port (f n).1) := by
  intro i l
  have e := pins (f n).1 (f n).2 (f (↑n-1)).1 (f (↑n-1)).2 ⟨i,l⟩
  let j : Int := -13+↑i-↑(48*n)
  rw [show run (sheet f 0) (48*n) (-13+↑i)=frame (sheet f 0) (48*n) j by
    rw [frame,show j+↑(48*n)= -13+↑i by unfold j;omega],idle,sheet,
    show (48*n)%12=0 by omega]
  dsimp only at e
  rw [e]
  split
  · rw [show -j/48=↑n by unfold j;omega,
      show (-j%48).toNat=13-i by unfold j;omega]
  rw [show -j/48=↑n-1 by unfold j;omega,
    show (-j%48).toNat=61-i by unfold j;omega]

def empty : Letter := (false,false)

def labels (w : List Letter) : Stream :=
  fun i => if i<0 then empty else w[i.toNat]?.getD empty

def install (w : List Letter) := sheet (labels w) 0

theorem period (i : Int) : install [] (i+48)=install [] i := by
  have a (j : Int) : labels [] j=empty := by simp [labels]
  rw [install,sheet,sheet,a,a,show -(i+48)%48= -i%48 by omega]

theorem outside (w : List Letter) (i : Int) (h : i≤ -48*(w.length:Int) ∨ 0<i) :
    install w i=install [] i := by
  have e : labels w (-i/48)=labels [] (-i/48) := by
    by_cases b : -i/48<0
    · simp [labels,b]
    simp [labels,List.getElem?_eq_none (show w.length≤(-i/48).toNat by omega)]
  rw [install,install,sheet,sheet,e]

theorem alarm (w : List Letter) (t : Nat) :
    listen (install w) t=true ↔
      ∃ n : Nat, t=48*n+9 ∧ (w[n]?.getD empty).1=true := by
  simpa [listen,install,labels] using zero (labels w) t

theorem anyFlag (w : List Letter) :
    (∃ t, listen (install w) t=true) ↔ ∃ v∈w, v.1=true := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨n,e,g⟩ := (alarm w t).mp h
    by_cases b : n<w.length
    · rw [List.getElem?_eq_getElem b] at g
      exact ⟨w[n],List.getElem_mem _,g⟩
    rw [List.getElem?_eq_none (by omega)] at g
    contradiction
  rintro ⟨v,g,h⟩
  obtain ⟨n,l,rfl⟩ := List.mem_iff_getElem.mp g
  exact ⟨_,(alarm w _).mpr ⟨n,rfl,by rw [List.getElem?_eq_getElem l];exact h⟩⟩

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Carrier
