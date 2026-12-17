import Rule30.TrackGraftSource

/-! Assemble records in input order. Whole groups start on a
multiple of 2^d. A zero group retains exactly the last element of
each aligned run, so its occupied length halves at each turn. -/
namespace Rule30.TrackGraft
open HiddenTile.Ivy.Fifo (Word)
open TrackBrake (clock stop fuse)
set_option Elab.async false

theorem split (f : Nat → Word) (n m : Nat) :
    fuse f (n+m)=fuse f n++fuse (fun j => f (n+j)) m := by
  induction m with
  | zero => simp [fuse]
  | succ m ih => rw [←Nat.add_assoc,fuse,ih,fuse,List.append_assoc]

theorem flat (f : Nat → Word) (g : Bool → Word) (n : Nat) :
    fuse (fun i => (f i).flatMap g) n=(fuse f n).flatMap g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fuse,ih,fuse,List.flatMap_append]

theorem uniform (f : Nat → Word) (n : Nat) (u : Word)
    (h : ∀i<n,f i=u) : fuse f n=copies n u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fuse,h _ (by omega),ih (fun i e => h i (by omega)),copies,copies,
      ←List.replicate_append_replicate (n:=n) (m:=1),List.flatten_append]
    simp

theorem sparse (f : Nat → Word) (n m : Nat)
    (h : ∀i<n,f i=if m∣i+1 then [false] else []) :
    fuse f n=List.replicate (n/m) false := by
  induction n with
  | zero => simp [fuse]
  | succ n ih =>
    rw [fuse,h n (by omega),ih (fun i e => h i (by omega)),Nat.succ_div]
    split
    · exact (List.replicate_append_replicate (n:=n/m) (m:=1) (a:=false))
    simp

variable {d k n : Nat} {w : Data} {y : Bool}

theorem local_part (g : Group d) (e : 2^d∣n) (l : k≤d+1)
    (f : Nat → Word) (h : ∀i p,g.pairs[i]?=some p → f i=part d (n+i) k p) :
    fuse f (2^d)=g.frame k := by
  have r (i : Nat) (u : i<2^d) : g.pairs[i]?=some (g.free ⟨i,u⟩,g.bit) := by
    rw [Group.pairs,Group.heads,List.getElem?_eq_getElem (by simpa using u),List.getElem_map,
      List.getElem_ofFn]
  cases k with
  | zero =>
    rw [Group.frame,←show g.heads.length=2^d by simp [Group.heads]]
    apply TrackBrake.direct
    intro i a s
    have t : g.pairs[i]?=some (a,g.bit) := by rw [Group.pairs,List.getElem?_map,s];rfl
    rw [h _ _ t];rfl
  | succ k =>
    rw [Group.frame]
    split
    · rename_i a
      apply uniform
      intro i u
      rw [h _ _ (r i u),a];rfl
    rename_i a
    have s : k≤d := by omega
    have div : 2^k∣n := Nat.dvd_trans (Nat.pow_dvd_pow 2 s) e
    have q : 2^d/2^k=2^(d-k) := by
      rw [show 2^d=2^k*2^(d-k) by rw [←Nat.pow_add,Nat.add_sub_of_le s],
        Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
    rw [←q]
    apply sparse
    intro i u
    rw [h _ _ (r i u),part,if_neg (by omega),if_neg a,width]
    have b : k+1 ≤ TrackBrake.depth d (n+i+1)+1 ↔ 2^k ∣ i+1 := by
      rw [Nat.succ_le_succ_iff,
        TrackBrake.layer _ _ _ s,show n+i+1=n+(i+1) by omega]
      exact (Nat.dvd_add_iff_right div).symm
    simp only [b]

theorem assembly (v : List (Group d)) (l : k≤d+1) (e : 2^d∣n)
    (f : Nat → Word) (h : ∀i p,(data v)[i]?=some p → f i=part d (n+i) k p) :
    fuse f (data v).length=stream v k := by
  induction v generalizing n f with
  | nil => rfl
  | cons g v ih =>
    have q : data (g::v)=g.pairs++data v := rfl
    rw [q] at h
    rw [q,List.length_append,split,Group.count,show stream (g::v) k=g.frame k++stream v k from rfl]
    congr 1
    · apply local_part g e l
      intro i p z
      apply h
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp z).choose,z]
    apply ih (n:=n+2^d) (Nat.dvd_add e (Nat.dvd_refl _))
    intro i p z
    rw [Nat.add_assoc]
    apply h
    rw [List.getElem?_append_right (by rw [Group.count];omega),Group.count,Nat.add_sub_cancel_left,z]

theorem snapshot_frame (v : List (Group d)) (l : tickAt k y≤stop d) :
    snapshot (load d (data v)) d (tickAt k y) (data v).length y=(stream v k).flatMap (code y) := by
  let f (i : Nat) := part d i k ((data v)[i]?.getD (false,false))
  have a : fuse f (data v).length=stream v k := by
    apply assembly v (n:=0) (by unfold tickAt stop clock at l;omega) (Nat.dvd_zero _)
    intro i p e
    simp only [f,e,Option.getD_some,Nat.zero_add]
  rw [←a,←flat,snapshot]
  have b (n : Nat) (p : n≤(data v).length) :
      fuse (fun i => board (load d (data v)) d (tickAt k y) i y) n=
      fuse (fun i => (f i).flatMap (code y)) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have e := List.getElem?_eq_getElem (show n<(data v).length by omega)
      rw [fuse,fuse,ih (by omega),component e l]
      simp only [f,e,Option.getD_some]
  exact b _ (Nat.le_refl _)

end Rule30.TrackGraft
