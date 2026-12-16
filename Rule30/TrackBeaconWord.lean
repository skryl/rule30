import Rule30.CompassQueueFastTape

/-! A binary payload above a three-bit stack. The stack has separate
presence and data bits. The data field starts after five presence tests.
Consequently a contiguous group of five occupied cells is enough to
read its first data bit without knowing any data from the suffix. -/
namespace Rule30.TrackBeacon
open Rotor.Front.Pair.Compass

abbrev Word := List Bool

def code (P : Word) : Word → Nat
  | [] => 32768*Queue.body P
  | b::w => 2+16384*b.toNat+8*code P w

def marker : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 18
  | 3 => 146
  | 4 => 1170
  | _ => 9362

def tip (w : Word) := w.head?.getD false

theorem marker.full {n : Nat} (g : 5≤n) : marker n=9362 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le g
  rw [Nat.add_comm]
  rfl

theorem marker.bound (n : Nat) : marker n≤9362 := by
  by_cases e : 5≤n
  · exact Nat.le_of_eq (marker.full e)
  have h : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl <;> decide

theorem marker.next (n : Nat) : 2+8*marker n=marker (n+1)+32768*(if n<5 then 0 else 2) := by
  by_cases e : 5≤n
  · rw [marker.full e, marker.full (n:=n+1) (by omega),if_neg (by omega)]
  · have h : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide

theorem total (P w : Word) :
    ∃a,code P w=marker w.length+16384*(tip w).toNat+32768*a := by
  induction w with
  | nil => exact ⟨Queue.body P,(Nat.zero_add _).symm⟩
  | cons b w ih =>
    obtain ⟨a,h⟩ := ih
    refine ⟨(if w.length<5 then 0 else 2)+4*(tip w).toNat+8*a,?_⟩
    rw [code,h,List.length_cons,show tip (b::w)=b by rfl]
    have g := marker.next w.length
    omega

theorem atData (P w : Word) (e : 5≤w.length) :
    ∃a,code P w=9362+2^14*((tip w).toNat+2*a) := by
  obtain ⟨a,h⟩ := total P w
  rw [marker.full e] at h
  exact ⟨a,by omega⟩

theorem atMarker (P w : Word) (i : Nat) (hi : i≤4) (hw : i≤w.length) :
    ∃a,code P w=marker i+2^(3*i+1)*((decide (i<w.length)).toNat+2*a) := by
  induction i generalizing w with
  | zero =>
    cases w with
    | nil =>
      exact ⟨8192*Queue.body P,by simp [code,marker,Bool.toNat];omega⟩
    | cons b w =>
      exact ⟨4096*b.toNat+2*code P w,by simp only [code,List.length_cons,
        Nat.zero_lt_succ, decide_true,Bool.toNat_true,marker];omega⟩
  | succ i ih =>
    cases w with
    | nil => simp at hw
    | cons b w =>
      rw [List.length_cons] at hw ⊢
      obtain ⟨a,h⟩ := ih w (by omega) (by omega)
      simp only [code,h,Nat.succ_lt_succ_iff]
      have h' : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
      refine ⟨a+2^(9-3*i)*b.toNat,?_⟩
      rcases h' with rfl|rfl|rfl|rfl <;> simp only [marker] <;> omega

theorem extend (P u v : Word) : code P u≤code P (u++v) := by
  induction u with
  | nil =>
    rw [List.nil_append]
    induction v with
    | nil => exact Nat.le_refl _
    | cons b v ih => rw [show code P (b::v)=2+16384*b.toNat+8*code P v by rfl];omega
  | cons b u ih => rw [List.cons_append,code,code];omega

end Rule30.TrackBeacon
