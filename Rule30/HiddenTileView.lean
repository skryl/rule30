import Rule30.HiddenTileRoute

/-!
Prior to the gate, the seven fixed sites of the detector see only the
idle carrier and the dormant tile. A short checked margin suffices,
since each full transit brings the front ten sites nearer.
-/
namespace Rule30.HiddenTile.Station
open Ruler (frame)

def block (t : Nat) := (clock false t) * (1+2^26+2^52+2^78)

def margin (u : Nat) := if u<10 then 83-u else 73-u

set_option maxHeartbeats 5000000 in
theorem blockBits : ∀ t : Fin 68, ∀ i : Fin 83,
    (block t.val).testBit i.val=lane false t.val (↑i.val) := by
  decide +kernel

theorem blockRead {x : Row} {j i : Int} {t k p m : Nat}
    (s : Strip x j k p) (a : m≤k) (e : p%2^m=block t%2^m)
    (small : m≤83) (time : t<68) (lo : j≤i) (hi : i<j+m) :
    x i=lane false t (i-j) := by
  have u : (i-j).toNat<m := by omega
  have z := s.trim a e (i-j).toNat u
  rw [show j+↑(i-j).toNat=i by omega,Nat.testBit_mod_two_pow,decide_eq_true u,Bool.true_and] at z
  rw [z,blockBits ⟨t,time⟩ ⟨(i-j).toNat,by omega⟩]
  dsimp only
  rw [show (↑(i-j).toNat : Int)=i-j by omega]

set_option maxHeartbeats 15000000 in
theorem marginTable : ∀ t : Fin 68, ∀ i : Fin (stage t.val).count,
    margin t.val ≤ (stage t.val).width i.val ∧
    (stage t.val).value i.val%2^(margin t.val)=block t.val%2^(margin t.val) := by
  decide +kernel

theorem firstTable : ∀ t : Fin 68,
    73-t.val≤234-2*t.val ∧
    (seedRun false t.val)%2^(73-t.val)=block t.val%2^(73-t.val) := by
  decide +kernel

theorem view {x : Row} {j : Int} (h : Ready x j) {u : Nat} (hu : u<68) :
    ∀ i<j-78+margin u, frame x u i=lane false u (i-j) := by
  obtain ⟨f,r,hr,w⟩ := h.strip u (by omega)
  obtain ⟨a,e⟩ := marginTable ⟨u,hu⟩ ⟨r,hr⟩
  intro i hi
  have v : frame x u i=lane false u (i-(j-78)) := by
    by_cases l : i<j-78
    · exact f _ l
    exact blockRead (m:=margin u) w a e (by unfold margin;split <;> omega) hu (by omega) hi
  rw [v,lane,lane,show (i-(j-78))%26=(i-j)%26 by omega]

theorem first {x : Row} {d : Int} (h : Loaded x d false) {u : Nat} (hu : u<68) :
    ∀ i<d-78+↑(73-u), frame x u i=lane false u (i-d) := by
  obtain ⟨f,w⟩ := h.strip u (Nat.le_of_lt hu)
  obtain ⟨a,e⟩ := firstTable ⟨u,hu⟩
  intro i hi
  have v : frame x u i=lane false u (i-(d-78)) := by
    by_cases l : i<d-78
    · exact f _ l
    exact blockRead (m:=73-u) (j:=d-78) w a e (by omega) hu (by omega) hi
  rw [v,lane,lane,show (i-(d-78))%26=(i-d)%26 by omega]

theorem near (n t : Nat) (ht : t≤transit n+9) :
    ∀ i≤ -↑t, frame (carrier n) t i=lane false t (i-lip n) := by
  intro i hi
  by_cases early : t<68
  · rw [first (loaded n) early i (by unfold start lip port moment transit;omega),
      lane,lane,show (i-start n)%26=(i-lip n)%26 by unfold start;omega]
  let v := t/68-1
  let u := t%68
  have time : t=68*(v+1)+u := by unfold u v;omega
  have small : u<68 := by unfold u;omega
  have l : i<start n-78*↑(v+1)-78+margin u := by
    unfold start lip port moment transit margin at *
    split <;> omega
  have a := view ((loaded n).place v) small i l
  rw [←Ruler.add,←time,lane,clock,show u%17=t%17 by omega,
    show (i-(start n-78*↑(v+1)))%26=(i-lip n)%26 by unfold start;omega] at a
  exact a

theorem idleView {x : Row} {n : Nat} {b : Bool} (h : Upper x n b) {t : Nat}
    (ht : t≤transit n+9) (i : Int) (lo : -6≤i) (hi : i≤0) :
    run x t i=braid (labels b) t (i-↑t-lip n) := by
  have eq : run x t i=frame x t (i-↑t) := by rw [frame,Int.sub_add_cancel]
  rw [eq]
  by_cases z : i-↑t<lip n
  · exact h.stored ht _ (by unfold port moment;omega) z
  rw [h.high _ _ (by omega),near n t ht _ (by omega),braid,labels,
    decide_eq_false (by omega),Bool.and_false]

end Rule30.HiddenTile.Station
