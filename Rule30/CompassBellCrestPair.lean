import Rule30.CompassBellCrestAim

/-!
No westbound pulse is marked. A finite record and an all-zero
interval at departure give an equivalent test using two stationary
sites. The sites show 00 up to the first high right cell. At odd
distance the same right cell must be high again one tick later.
Both positions and the length of silence depend on the reader.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
open Pulse (Word)
open Ruler (frame)

def blank (s : Int) (n : Nat) (x : Row) :=
  decide (∀ i : Fin n, x (s-↑i.val-1)=false)

theorem blank_iff (s : Int) (n : Nat) (x : Row) :
    blank s n x=true ↔ ∀ i : Int, s-↑n≤i → i<s → x i=false := by
  rw [blank,decide_eq_true_eq]
  constructor
  · intro h i l u
    specialize h ⟨(s-i-1).toNat,by omega⟩
    rwa [show s-↑(s-i-1).toNat-1=i by omega] at h
  exact fun h i => h _ (by omega) (by omega)

theorem agrees_iff (d : Word) (x : Row) : agrees d x=true ↔ start d x := by
  rw [agrees,decide_eq_true_eq]
  unfold start origin
  constructor
  · intro h i l u
    specialize h ⟨(-i).toNat,by omega⟩
    rwa [show -(↑(-i).toNat:Int)=i by omega] at h
  exact fun h i => h _ (by omega) (by omega)

theorem all_clear {n : Nat} (pos : 0<n) (d : Word) (x : Row) :
    passes d x n ↔ start d x ∧ blank (origin d) n x=true := by
  rw [passes,blank_iff]
  apply and_congr_right
  intro s
  rw [HeadContact.reaches_iff s.high]
  constructor
  · rintro ⟨h,e⟩ i l u
    by_cases f : origin d-↑n=i
    · rw [←f,←h.read s.high pos,e]
    exact h _ (by omega) u
  intro h
  have f : HeadContact.Clear x (origin d) n := fun i l u => h i (by omega) u
  exact ⟨f,by rw [f.read s.high pos,h _ (by omega) (by omega)]⟩

namespace Reader
variable (r : Reader)

def flag (t : Nat) : Bool :=
  agrees r.data (r.row t) && blank (origin r.data) (r.post t) (r.row t)

def pair (t : Nat) :=
  let j := site r.data r.post t
  let k := r.post t/2
  start r.data (r.row t) ∧
  (∀ i<k, run r.x (t+i) (j-1)=false ∧ run r.x (t+i) j=false) ∧
  run r.x (t+k) j=true ∧ run r.x (time r.post t) j=true

theorem screen (t : Nat) :
    r.flag t=true ↔ start r.data (r.row t) ∧
      StationGap.Reads (run r.x t) (site r.data r.post t) (r.post t) := by
  rw [flag,Bool.and_eq_true,agrees_iff,blank_iff,
    show site r.data r.post t=origin r.data+↑t-↑(r.post t/2:Nat) by unfold site time;omega,
    StationGap.at_time]
  exact and_congr_right fun h => ⟨fun u => ⟨u,h.high⟩,fun e => e.1⟩

theorem observed (t : Nat) : r.flag t=true ↔ r.pair t := by
  rw [r.screen,pair,StationGap.Reads,StationGap.Ring,StationGap.Quiet]
  simp only [←run_add]
  apply and_congr_right
  intro _
  rw [and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro h
  by_cases e : r.post t%2=1
  · rw [show time r.post t=t+r.post t/2+1 by unfold time;omega,run,step,h]
    simp [e,localRule]
  rw [show time r.post t=t+r.post t/2 by unfold time;omega,h]
  simp [e]

theorem crossing {t : Nat} (pos : 0<r.post t) :
    r.flag t=true ↔ passes r.data (r.row t) (r.post t) := by
  rw [flag,Bool.and_eq_true,agrees_iff,all_clear pos]

end Reader
end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
