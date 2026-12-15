import Rule30.TransitStrideSet

/-!
A concrete test for equality of *all* of ForwardSlice's observation
sets on two chosen inputs. An early matching suffix and a late
period bound can meet at exactly the first depth of disagreement.
-/
namespace Rule30.Transit.Stride
open ForwardSlice (lag span)
open Ruler (frame)

variable {m p q s u z k : Nat} {a : Int} {x : Row}

private theorem matchSlot (pos : 0<p) (d : m ∣ p) (g : s%m=u%m) (t L : Nat) :
    ∃ w<p, (L+w)%m=t%m ∧ (s+t)%p=(u+(L+w))%p := by
  let w := (s+t+p-(u+L)%p)%p
  have v := Nat.mod_lt (u+L) pos
  have e : (s+t)%p=(u+(L+w))%p := by
    unfold w
    rw [←Nat.add_assoc,Nat.add_mod_mod,←Nat.mod_add_mod (u+L) p,Nat.add_sub_cancel' (by omega),
      Nat.add_mod_right]
  have f : (s+t)%m=(u+(L+w))%m :=
    by rw [←Nat.mod_mod_of_dvd _ d,e,Nat.mod_mod_of_dvd _ d]
  rw [←Nat.mod_add_mod s m,g,Nat.mod_add_mod] at f
  have pm : 0<m := Nat.pos_of_dvd_of_pos d pos
  let a := m-u%m
  have cancel (i : Nat) : (a+(u+i))%m=i%m := by
    rw [←Nat.add_mod_mod a (u+i) m,←Nat.mod_add_mod u m,Nat.add_mod_mod,←Nat.add_assoc,
      show a+u%m=m from Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt _ pm)),Nat.add_mod_left]
  exact ⟨w,Nat.mod_lt _ pos,by rw [←cancel t,←cancel (L+w),←Nat.add_mod_mod a,←f,Nat.add_mod_mod],e⟩

theorem Repeat.walk (h : Repeat x q a) (i : Nat) :
    Repeat x (q*2^i) (a-i) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two,show a-↑(i+1:Nat)=a-↑i-1 by omega]
    exact ih.twice

theorem sameSets (r : Repeat x q (a-↑k-↑(z-1:Nat)+1))
    (pos : 0<q) (limit : q≤2^k) (d : m ∣ q) (g : s%q=u%q) :
    views lag a m z (frame x s)=views lag a m z (frame x u) := by
  have one (s u : Nat) (phase : s%q=u%q) {l c f}
      (b : views lag a m z (frame x s) l c f) :
      views lag a m z (frame x u) l c f := by
    obtain ⟨t,y,rfl,rfl⟩ := b
    by_cases e : l<k
    · refine ⟨t,y,rfl,(transfer (r.shrink (b:=a-↑l-↑(z-1:Nat)) (by omega))
        y y ?_).symm⟩
      rw [←Nat.mod_add_mod s q,phase,Nat.mod_add_mod]
    let i := l-k+1
    have pp : 0<q*2^i := Nat.mul_pos pos (Nat.two_pow_pos _)
    have small : q*2^i≤span l := by
      apply Nat.le_trans (Nat.mul_le_mul_right _ limit)
      rw [span,←Nat.pow_add,show k+i=l+1 by unfold i;omega]
      exact Nat.le_refl _
    have em : s%m=u%m := by rw [←Nat.mod_mod_of_dvd _ d,phase,Nat.mod_mod_of_dvd _ d]
    obtain ⟨w,h,c,e₁⟩ := matchSlot pp (Nat.dvd_trans d (Nat.dvd_mul_right _ _)) em t (span l)
    have e₂ : lag (span l+w)=l :=
      ForwardSlice.band (Nat.le_add_right _ _) (by rw [ForwardSlice.expand];omega)
    exact ⟨span l+w,e₂,c,(transfer ((r.walk i).shrink
      (b:=a-↑l-↑(z-1:Nat)) (by unfold i;omega)) y e₂ e₁).symm⟩
  funext l c f
  exact propext ⟨one s u g,one u s g.symm⟩

end Rule30.Transit.Stride
