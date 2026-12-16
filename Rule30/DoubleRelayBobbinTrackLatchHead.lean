import Rule30.DoubleRelayBobbinTrackLatchLayout

/-! The extra frames are used only on entry lanes. One leading frame
absorbs the new zero. Any number of its filler descendants can follow
it without changing the lane or the reading of the ordinary payload. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {α : Type} (a : Alphabet α) (c : Controller α) {l : Lane}

def rimCell (b : Bool) := if b then headBlock a true (bank a c) else bank a c
def rim (u : Word) := u.flatMap (rimCell a c)
def panel (u : Word) := headBlock a false (bank a c) ++ rim a c u

theorem bank_dvd (l : Lane) : l.stride (enlarge a).B ∣ (bank a c).length := by
  rw [bank_length];exact ((enlarge a).sound c).stride l

theorem head_length_bank (z : Bool) :
    (headBlock a z (bank a c)).length=(bank a c).length+16*(enlarge a).B := by
  have := port_inside a z
  exact frame_length _ (by omega)

theorem head_dvd (l : Lane) (z : Bool) :
    l.stride (enlarge a).B ∣ (headBlock a z (bank a c)).length := by
  rw [head_length_bank]
  exact Nat.dvd_add (bank_dvd a c l) l.divides

theorem rim_dvd (l : Lane) (u : Word) : l.stride (enlarge a).B ∣ (rim a c u).length := by
  induction u with
  | nil => exact Nat.dvd_zero _
  | cons b u ih =>
    rw [rim,List.flatMap_cons,List.length_append]
    exact Nat.dvd_add (by cases b;exact bank_dvd a c _;exact head_dvd a c _ _) ih

theorem panel_dvd (l : Lane) (u : Word) : l.stride (enlarge a).B ∣ (panel a c u).length := by
  rw [panel,List.length_append]
  exact Nat.dvd_add (head_dvd a c _ _) (rim_dvd a c _ _)

def view (a : Alphabet α) (l : Lane) :=
  pick (l.stride (enlarge a).B) (l.offset (enlarge a).B)

theorem view_append (x y : Word) (h : l.stride (enlarge a).B ∣ x.length) :
    view a l (x++y)=view a l x++view a l y := by
  have b := (enlarge a).base
  rw [view,pick_append (l.positive b) (l.bound b),Nat.mod_eq_zero_of_dvd h,
    Nat.sub_zero,Nat.add_mod_right,Nat.mod_eq_of_lt (l.bound b)]

theorem head_project (z : Bool) (i : inlet l) :
    view a l (headBlock a z (bank a c))=headData a c l z ++ Z (tailCount a l) := by
  let B := (enlarge a).B
  have b : 2≤B := (enlarge a).base
  have e : port a z<B/2 := port_inside _ _
  have y : port a z≤l.offset B := by
    rcases i with rfl|rfl|rfl <;> simp only [Lane.offset] <;> omega
  have u := l.bound b
  have d := l.positive b
  have f : (port a z+l.stride B-1-l.offset B)/l.stride B=0 :=
    Nat.div_eq_of_lt (by omega)
  have t : l.addr B (port a z)=l.offset B-port a z := by
    rw [Lane.addr,Nat.mod_eq_of_lt (show port a z<l.stride B by omega),
      show l.offset B+l.stride B-port a z=l.offset B-port a z+l.stride B by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have r : (16*B-port a z+l.stride B-1-l.addr B (port a z))/l.stride B=tailCount a l := by
    rw [t,show 16*B-port a z+l.stride B-1-(l.offset B-port a z)=
        (l.stride B-1-l.offset B)+16*B by omega]
    have k := Nat.mul_div_cancel' (l.divides (B:=B))
    conv => lhs;arg 1;arg 2;rw [←k]
    rw [Nat.add_mul_div_left _ _ d,Nat.div_eq_of_lt (show l.stride B-1-l.offset B<l.stride B by omega),
      Nat.zero_add]
    rfl
  rw [view,headBlock,pick_frame l _ _ _ (enlarge a).base (bank_dvd a c l),head_read a c i,f,r]
  rfl

theorem head_erase (z : Bool) (i : inlet l) (h : live l=false) :
    ∃n,view a l (headBlock a z (bank a c))=Z n := by
  rw [head_project a c z i,headData,h,if_neg (by decide),←Z_add]
  exact ⟨_,rfl⟩

theorem head_emit (z : Bool) (i : inlet l) (h : live l=true) :
    Z (!z).toNat ++ view a l (headBlock a z (bank a c))=
      headBlock a z [true] ++ List.replicate (fillCount a c l z) true ++ finish a := by
  rw [head_project a c z i,headData,h,if_pos rfl]
  have p := trim_restore ((enlarge a).room c l)
    (show Z 0 <+: lead a z from ⟨_,rfl⟩) (back a l)
  rw [show Z 0=[] by rfl,List.nil_append,Nat.add_zero] at p
  have k : Z (!z).toNat ++ lead a z=headBlock a z [true] := by
    cases z with
    | true => rfl
    | false =>
      have g : Z 1 <+: headBlock a false [true] :=
        frame_left _ (by have := port_positive a false;omega)
      obtain ⟨s,e⟩ := g
      rw [lead,←e]
      rfl
  rw [p,←List.append_assoc,←List.append_assoc,k]
  rfl

theorem rim_junk (k : Nat) :
    rim a c (List.replicate k false)=(List.replicate k true).flatMap (emit (bank a c)) := by
  induction k with
  | zero => simp only [rim,List.replicate_zero,List.flatMap_nil]
  | succ k ih =>
    rw [List.replicate_succ,List.replicate_succ,rim,List.flatMap_cons,List.flatMap_cons,←rim,ih]
    simp [rimCell,emit]

theorem head_expand (z : Bool) (i : inlet l) (h : live l=true) :
    ∃u,Z (!z).toNat ++ (view a l (headBlock a z (bank a c))).flatMap (emit (bank a c))=
       headBlock a z (bank a c) ++ rim a c u := by
  refine ⟨List.replicate (fillCount a c l z) false ++ [true],?_⟩
  have e := congrArg (List.flatMap (emit (bank a c))) (head_emit a c z i h)
  have restore (b : Bool) : (headBlock a b [true]).flatMap (emit (bank a c))=
      headBlock a b (bank a c) := by
    simp only [headBlock,frame,List.flatMap_append,Alphabet.zero_emit,List.flatMap_singleton]
    rfl
  rw [List.flatMap_append,Alphabet.zero_emit,List.flatMap_append,List.flatMap_append,
    finish,restore,restore,←rim_junk,List.append_assoc] at e
  rw [e]
  simp only [rim,List.flatMap_append,List.flatMap_singleton]
  simp [rimCell]

end Rule30.DoubleRelay.Bobbin.Track.Latch
