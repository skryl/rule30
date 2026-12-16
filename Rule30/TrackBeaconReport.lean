import Rule30.TrackBeaconVisit

/-! The first low in a group of five moving bits is a physical
countdown to the first empty visit. For a nonempty Weave input,
the last four commands and the empty visit all send the same low
on one common characteristic. The address of that characteristic
is a consequence, never an argument of the reader. -/
namespace Rule30.TrackBeacon
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Ruler (frame)
set_option Elab.async false

def mark (q : Clock) (x : Row) (k i : Nat) :=
  ((List.range i).all fun j => x (pin q k j)) && !x (pin q k i)

def Report (q : Clock) (x : Row) (i : Nat) :=
  ∃k t Q n,Visit q x k t Q n ∧ mark q (frame x t) k i=true

variable {q : Clock} {P w Q u : Word} {k K i t n : Nat}

theorem mark_iff (h : i≤4) :
    mark q (q.row (age q k P u)) k i=true ↔ u.length=i := by
  rw [mark,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true]
  simp only [List.mem_range]
  constructor
  · rintro ⟨a,b⟩
    have g : i≤u.length := by
      by_cases e : i≤u.length
      · exact e
      have v := a u.length (by omega)
      rw [presence q k P u (by omega) (by omega),decide_eq_true_eq] at v
      omega
    rw [presence q k P u h g,decide_eq_false_iff_not] at b
    omega
  intro l
  constructor
  · intro j e
    rw [presence q k P u (by omega) (by omega),decide_eq_true_eq]
    omega
  rw [presence q k P u h (by omega),decide_eq_false_iff_not]
  omega

theorem last_iff (a : Valid P w k) (h : i≤4) :
    (queue P w k).length=i ↔ Last P w (k+i) := by
  constructor
  · intro e
    constructor
    · intro j hj
      by_cases r : j<k
      · exact a j r
      have f := pace P w k (j-k)
      rw [Nat.add_sub_of_le (by omega)] at f
      rw [←List.length_pos_iff]
      omega
    rw [←List.length_eq_zero_iff,countdown (by omega)]
    omega
  rintro ⟨d,z⟩
  have f := pace P w k i
  rw [z,List.length_nil] at f
  by_cases g : (queue P w k).length<i
  · have e := d (k+(queue P w k).length) (by omega)
    rw [←List.length_pos_iff,countdown (by omega)] at e
    omega
  omega

theorem exactAt (v : Visit q (board q P w) k t Q n) (h : i≤4) :
    mark q (frame (board q P w) t) k i=true ↔ Last P w (k+i) := by
  obtain ⟨a,_,_,f,_⟩ := launch v
  rw [f,mark_iff h,last_iff a h]

theorem later (v : Visit q (board q P w) k t Q n) :
    clear q (frame (board q P w) t) k=false ↔ queue P w (k+4)=[] := by
  rw [(launch v).2.2.2.1,←Bool.not_eq_true,clear_iff,←closes]
  omega

theorem enough (e : w≠[]) (g : Last P w K) : 8≤K := by
  have h := pace P w 0 K
  rw [Nat.zero_add,g.2,List.length_nil,first,Weave.length] at h
  rw [←List.length_pos_iff] at e
  omega

theorem before (g : Last P w K) : Valid P w k ↔ k≤K := by
  refine ⟨?_,fun e j f => g.1 j (by omega)⟩
  intro a
  by_cases h : k≤K
  · exact h
  exact False.elim (a K (by omega) g.2)

theorem send (e : w≠[]) (g : Last P w K) (q : Clock) (h : i≤4) :
    ∃t n,Visit q (board q P w) (K-i) t P n ∧
      mark q (frame (board q P w) t) (K-i) i=true ∧
      frame (board q P w) t (q.tap (3*K+1))=false := by
  obtain ⟨t,n,v⟩ := reaches (q:=q) ((before g (k:=K-i)).mpr (by omega))
  have a : K-i+i=K := by have := enough e g;omega
  have b := (exactAt v h).mpr (by rw [a];exact g)
  refine ⟨t,n,v,b,?_⟩
  rw [mark,Bool.and_eq_true,Bool.not_eq_true',pin,a] at b
  exact b.2

theorem earlier (g : Last P w K) (v : Visit q (board q P w) k t Q n) (e : k+4<K) :
    ∀j,j≤4 → frame (board q P w) t (pin q k j)=true := by
  have a : clear q (frame (board q P w) t) k=true :=
    Eq.mp (Bool.not_eq_false _) (fun h => g.1 (k+4) e ((later v).mp h))
  rw [clear,List.all_eq_true] at a
  exact fun j h => a j (List.mem_range.mpr (by omega))

theorem report (q : Clock) (P : Word) (e : w≠[]) (h : i≤4) :
    Report q (board q P w) i ↔
      Halts CTS.next CTS.halted (CTS.initial (Shape.table P) (Weave.input w)) := by
  rw [stops]
  constructor
  · rintro ⟨k,t,Q,n,v,z⟩
    exact ⟨k+i,(exactAt v h).mp z⟩
  rintro ⟨K,g⟩
  obtain ⟨t,n,v,z,_⟩ := send e g q h
  exact ⟨K-i,t,P,n,v,z⟩

end Rule30.TrackBeacon
