import Rule30.DoubleRelayBobbinTrackActivity

/-! Four forced entries of every program. Both bit values occur on
both index parities. The stop lane supplies the lows, while the live
even lane for junk and guard supplies the highs. -/
namespace Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def Both (P : Word) := ∀ b : Bool,∀ q : Nat,q<2 → ∃i,i%2=q ∧ P[i]?=some b

theorem Both.within {P : Word} (h : Both P) (u v : Word) : Both (u++P++v) := by
  intro b q d
  obtain ⟨i,e,h⟩ := h b ((q+u.length)%2) (by omega)
  obtain ⟨l,_⟩ := List.getElem?_eq_some_iff.mp h
  refine ⟨u.length+i,by omega,?_⟩
  rw [List.getElem?_append_left (by rw [List.length_append];omega),
    List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,h]

namespace Alphabet
variable {α : Type} (a : Alphabet α) (c : Controller α)

theorem program_wide : 16*a.B≤(a.program c).length := by
  rw [program_length,size]
  exact Nat.le_mul_of_pos_right _ (a.capacity_pos c)

private theorem low {s : Sym α} (e : ok c .stop s=true) (h : a.place s≤a.B) :
    (a.program c)[a.B-a.place s]?=some false := by
  have v := a.read c e
  have l := a.base
  have n : 0<a.room c .stop := Nat.lt_of_lt_of_le (a.capacity_pos c) (a.min_room c _)
  have g : Lane.stop.addr a.B (a.place s)=a.B-a.place s := by
    rw [Lane.addr,Lane.offset,Lane.stride,Nat.mod_eq_of_lt (by omega : a.place s<2*a.B),
      show a.B+2*a.B-a.place s=a.B-a.place s+2*a.B by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have f := congrArg (fun u : Word => u[0]?) v
  dsimp only at f
  unfold payload at f
  rw [g,pick_at_of_pos (Lane.stop.positive a.base),Nat.mul_zero,Nat.zero_add,
    if_neg (by decide : ¬live .stop=true),Z,List.getElem?_replicate,if_pos n] at f
  exact f

theorem low_pair :
    (a.program c)[a.B]?=some false ∧ (a.program c)[a.B-1]?=some false := by
  exact ⟨a.low c (s:=.junk) rfl (Nat.zero_le _),
    a.low c (s:=.guard) rfl (Nat.le_trans (by decide : 1≤2) a.base)⟩

theorem high_even : (a.program c)[4*a.B]?=some true := by
  have e := a.filled c (l:=.even) (s:=.junk) rfl rfl
  rw [block_junk,Lane.stride,Lane.offset,expand,tape_junk,extra] at e
  have n : 0<a.room c .even := Nat.lt_of_lt_of_le (a.capacity_pos c) (a.min_room c _)
  have g := congrArg (fun u : Word => u[0]?) e
  dsimp only at g
  rw [pick_at_of_pos (by have := a.base; omega : 0<8*a.B),Nat.mul_zero,Nat.zero_add,
    List.getElem?_replicate,if_pos n] at g
  exact g

theorem high_odd : (a.program c)[12*a.B-1]?=some true := by
  have e := a.filled c (l:=.even) (s:=.guard) rfl rfl
  simp only [Lane.stride,Lane.offset,expand,tape_cons,parts] at e
  have g := congrArg (fun u : Word => u[1]?) e
  dsimp only at g
  have b := a.base
  have c' := a.program_wide c
  rw [pick_at_of_pos (by omega : 0<8*a.B),Nat.mul_one,show 8*a.B+4*a.B=12*a.B by omega,
    block,frame,show a.place .guard=1 from rfl,
    List.getElem?_append_left (by rw [List.length_append,Z_length];omega),
    List.getElem?_append_right (by rw [Z_length];omega),Z_length] at g
  exact g

theorem quadrants : Both (a.program c) := by
  intro b q h
  have p := a.base
  have u := Nat.mod_eq_zero_of_dvd a.even_B
  obtain ⟨e,f⟩ := a.low_pair c
  cases b
  · rcases (show q=0 ∨ q=1 by omega) with rfl|rfl
    · exact ⟨a.B,u,e⟩
    exact ⟨a.B-1,by omega,f⟩
  rcases (show q=0 ∨ q=1 by omega) with rfl|rfl
  · exact ⟨4*a.B,by omega,a.high_even c⟩
  exact ⟨12*a.B-1,by omega,a.high_odd c⟩

theorem raw_both {v : List (Sym α)} (h : v≠[]) : Both (a.raw c v) := by
  obtain ⟨s,u,rfl⟩ := List.exists_cons_of_ne_nil h
  rw [raw,tape_cons,block,frame,List.append_assoc (Z _ ++ _)]
  exact (a.quadrants c).within _ _

end Alphabet
end Rule30.DoubleRelay.Bobbin.Track
