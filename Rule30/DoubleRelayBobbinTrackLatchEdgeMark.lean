import Rule30.DoubleRelayBobbinTrackLatchSimulation

/-! Add a high at every bank position congruent to 2B modulo 4B.
Any existing read there is a live junk read, already high. This changes
only unconstrained positions, preserving every requested projection. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Edge
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {α : Type} (a : Alphabet α) (c : Controller α)

def marked (B : Nat) (u : Word) : Word :=
  List.ofFn fun i : Fin u.length =>
    if i.val%(4*B)=2*B then true else u[i]

def tag := marked (enlarge a).B (bank a c)
def P := (tag a c).dropLast

theorem tag_length : (tag a c).length=(enlarge a).size c := by
  rw [tag,marked,List.length_ofFn,bank_length]

theorem tag_dvd (l : Lane) : l.stride (enlarge a).B ∣ (tag a c).length := by
  rw [tag_length,←bank_length]
  exact bank_dvd a c l

theorem tag_bit (i : Nat) :
    (tag a c)[i]?=
      if i<(enlarge a).size c ∧ i%(4*(enlarge a).B)=2*(enlarge a).B then some true
      else (bank a c)[i]? := by
  rw [tag,marked,List.getElem?_ofFn,←bank_length]
  split
  · rename_i h
    rw [List.getElem?_eq_getElem h]
    simp only [h,true_and]
    split <;> rfl
  rename_i h
  rw [List.getElem?_eq_none (Nat.le_of_not_gt h),if_neg (fun k => h k.1)]

private theorem aligned {B i : Nat} (h : i%(4*B)=2*B) : i%(2*B)=0 := by
  rw [←Nat.mod_mod_of_dvd i (show 2*B∣4*B by exact Nat.mul_dvd_mul_right (by decide) _),
    h,Nat.mod_self]

private theorem free {B z i : Nat} {l : Lane} (b : 2≤B) (g : z<B/2)
    (u : i%l.stride B=l.addr B z) (h : i%(4*B)=2*B) :
    z=0 ∧ live l=true := by
  obtain ⟨k,e⟩ := l.position b g u
  have v : 2*B∣l.stride B := by
    cases l <;> apply Nat.mul_dvd_mul_right <;> decide
  have y := congrArg (·%(2*B)) e
  dsimp only at y
  rw [Nat.add_mod,aligned h,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (show z<2*B by omega),
    Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_trans v (Nat.dvd_mul_left _ k)),Nat.add_zero,
    Nat.mod_mod] at y
  cases l
  all_goals simp only [Lane.offset] at y
  all_goals first
    | rw [Nat.mod_eq_zero_of_dvd (Nat.mul_dvd_mul_right (by decide) _)] at y
    | rw [Nat.mod_eq_of_lt (by omega)] at y
  all_goals first | exact ⟨y,rfl⟩ | omega

theorem same {l : Lane} {s : Symbol α} (m : (l,s)∈sites a c) :
    pick (l.stride (enlarge a).B) (l.addr (enlarge a).B (address a s)) (tag a c)=
      pick (l.stride (enlarge a).B) (l.addr (enlarge a).B (address a s)) (bank a c) := by
  let B := (enlarge a).B
  have b := (enlarge a).base
  have p := l.positive b
  apply List.ext_getElem?
  intro j
  rw [pick_at_of_pos p,pick_at_of_pos p,tag_bit]
  split
  · rename_i t
    have x := free b (inside a s) (l:=l)
      (by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (l.addr_lt b _)]) t.2
    have e : s=Sum.inr .junk := injective a s _ x.1
    subst s
    have i := (pick_index p (l.addr B (address a (.inr .junk))) (bank a c) j).mpr
      (by rw [bank_length];exact t.1)
    rw [←pick_at_of_pos p]
    have q : pick (l.stride B) (l.addr B (address a (.inr .junk))) (bank a c)=
        List.replicate ((enlarge a).room c l) true := by
      rw [show address a (.inr .junk)=(enlarge a).place .junk from rfl]
      rw [body_read a c (s:=.junk) (l:=l) rfl,Alphabet.payload,if_pos x.2]
    rw [q,List.getElem?_replicate]
    rw [q,List.length_replicate] at i
    rw [if_pos i]
  rfl

theorem tag_end : (tag a c).getLast?=some false := by
  have u := end_bit a c
  rw [List.getLast?_eq_getElem?,bank_length] at u
  rw [List.getLast?_eq_getElem?,tag_length,tag_bit,if_neg _,u]
  intro p
  have z : 2*(enlarge a).B ∣ (enlarge a).size c-1 := Nat.dvd_of_mod_eq_zero (aligned p.2)
  have y : 2*(enlarge a).B ∣ (enlarge a).size c :=
    (sound a c).stride .rest
  have g : 2*(enlarge a).B ∣ 1 := by
    have := Nat.dvd_sub y z
    rwa [show (enlarge a).size c-((enlarge a).size c-1)=1 by omega] at this
  have := Nat.le_of_dvd (by decide) g
  have := (enlarge a).base
  omega

theorem P_last : P a c++[false]=tag a c := by
  obtain ⟨w,h⟩ := List.getLast?_eq_some_iff.mp (tag_end a c)
  rw [P,h,List.dropLast_concat]

end Rule30.DoubleRelay.Bobbin.Track.Latch.Edge
