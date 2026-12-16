import Rule30.DoubleRelayBobbinTrackLatchEdgeMark

/-! At quarter-stride sites the marked bank is uniformly high on
the two active entry lanes and uniformly low on the stopping lane.
The final negative quarter-stride site is high on either active lane. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Edge
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {α : Type} (a : Alphabet α) (c : Controller α)
local notation "B" => Alphabet.B (enlarge a)
local notation "T" => tag a c

private theorem junk (l : Lane) (j : Nat)
    (k : l.stride B*j+l.offset B<(T).length) :
    T[l.stride B*j+l.offset B]?=some (live l) := by
  have s := same a c ((body_site a c l .junk).mpr (((enlarge a).mem_slots c l .junk).mpr rfl))
  rw [show address a (.inr .junk)=0 from rfl,Lane.addr,Nat.zero_mod,Nat.sub_zero,
    Nat.add_mod_right,Nat.mod_eq_of_lt (l.bound (enlarge a).base),←view,bare_project] at s
  have q : view a l T=List.replicate ((enlarge a).room c l) (live l) := by
    rw [s,Alphabet.payload]
    cases live l <;> rfl
  have m := (pick_index (l.positive (enlarge a).base) (l.offset B) T j).mpr k
  rw [←pick_at_of_pos (l.positive (enlarge a).base),←view,q,List.getElem?_replicate]
  rw [←view,q,List.length_replicate] at m
  exact if_pos m

private theorem on_mask {i : Nat} (k : i<(T).length) (g : i%(4*B)=2*B) :
    T[i]?=some true := by
  rw [tag_length] at k
  rw [tag_bit,if_pos ⟨k,g⟩]

private theorem front_bit {l : Lane} (h : inlet l) (j : Nat)
    (k : l.stride B*j+l.stride B/4<(T).length) :
    T[l.stride B*j+l.stride B/4]?=some (live l) := by
  have x := (enlarge a).base
  rcases h with rfl|rfl|rfl
  · apply on_mask a c k
    change (8*B*j+8*B/4)%(4*B)=2*B
    rw [show 8*B*j+8*B/4=4*B*(2*j)+2*B by simp only [Nat.mul_assoc,Nat.mul_left_comm B 2];omega,
      Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
  · have e : 16*B*j+16*B/4=8*B*(2*j)+4*B := by simp only [Nat.mul_assoc,Nat.mul_left_comm B 2];omega
    simp only [Lane.stride,e] at k ⊢
    exact junk a c .even (2*j) k
  simp only [Lane.stride,show 2*B/4=B/2 by omega] at k ⊢
  exact junk a c .rest j k

theorem stripe {l : Lane} (h : inlet l) :
    pick (l.stride B) (l.stride B/4) T=List.replicate ((enlarge a).room c l) (live l) := by
  have p := l.positive (enlarge a).base
  have u := pick_length_of_dvd p (by omega : l.stride B/4<l.stride B)
    T rfl (tag_dvd a c l)
  rw [tag_length] at u
  apply List.ext_getElem?
  intro i
  by_cases t : i<(enlarge a).room c l
  · rw [List.getElem?_replicate,if_pos t,pick_at_of_pos p]
    exact front_bit a c h i ((pick_index p _ _ _).mp (by rw [u]; exact t))
  rw [List.getElem?_replicate,if_neg t,List.getElem?_eq_none (by rw [u];exact Nat.le_of_not_gt t)]

theorem flag {l : Lane} (h : inlet l) (u : live l=true) :
    T[(T).length-l.stride B/4]?=some true := by
  have p := l.positive (enlarge a).base
  have x := (enlarge a).base
  have m : 0<(T).length := by rw [tag_length]; exact (enlarge a).size_pos c
  obtain ⟨k,v⟩ := tag_dvd a c l
  cases k with
  | zero => rw [v,Nat.mul_zero] at m;omega
  | succ k =>
    rw [Nat.mul_succ] at v
    have r : (T).length-l.stride B/4<(T).length := by
      cases l <;> simp only [Lane.stride] at * <;> omega
    rcases h with rfl|rfl|rfl
    · apply on_mask a c r
      change ((T).length-8*B/4)%(4*B)=2*B
      simp only [Lane.stride] at v
      rw [show (T).length-8*B/4=4*B*(2*k+1)+2*B by
        rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc,Nat.mul_left_comm B 2];rw [Nat.mul_assoc] at v;omega,
        Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
    · simp only [Lane.stride] at v r ⊢
      have e : (T).length-16*B/4=8*B*(2*k+1)+4*B := by
        rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc,Nat.mul_left_comm B 2];rw [Nat.mul_assoc] at v;omega
      rw [e] at r ⊢
      exact junk a c .even (2*k+1) r
    exact False.elim ((by decide : live .stop ≠ true) u)

end Rule30.DoubleRelay.Bobbin.Track.Latch.Edge
