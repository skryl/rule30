import Rule30.ForwardLoomSeamSpare

/-! A precise separation of the sampled archive and the alarm. -/
namespace Rule30.ForwardLoom.Seam
open Watched Watched.Control

theorem LeftOf.received {x y : Row} {k : Int} {t : Nat}
    (h : LeftOf x y k) (l : ↑t+1≤k) :
    alarm.fires (run x t) ↔ alarm.fires (run y t) := by
  rw [alarm_iff,alarm_iff,h.propagate t _ (by omega),h.propagate t _ (by omega)]

theorem LeftOf.align {x y : Row} {i : Nat}
    (a : LeftOf x y (13+↑(date i))) (f : Dated y (some i)) :
    Dated x (some i) := by
  obtain ⟨⟨⟨g,h⟩,b⟩,⟨z,u⟩,⟨⟨j,k⟩,r⟩⟩ := f
  have v : date i=2*(10*i+10) := by unfold date shift;omega
  refine ⟨⟨⟨(a.received (by omega)).mpr g,?_⟩,?_⟩,⟨?_,?_⟩,⟨⟨?_,?_⟩,?_⟩⟩
  · intro t l p
    exact h _ l ((a.received (by omega)).mp p)
  · rw [flag,a.propagate _ _ (by omega),a.propagate _ _ (by omega)]
    exact b
  · rw [beat,a.propagate _ _ (by omega)]
    exact z
  · intro s l
    rw [beat,a.propagate _ _ (by omega)]
    exact u _ l
  · rw [a.propagate _ _ (by omega)];exact j
  · rw [a.propagate _ _ (by omega)];exact k
  intro t l
  rw [gapAt,a.propagate _ _ (by omega),a.propagate _ _ (by omega)]
  exact r _ l

theorem Prefix.insensitive {u : Word} {q : Bool} {n : Nat} (h : Prefix u q n)
    (v : Word) {x : Row} (e : LeftOf x (frameAt u v) 13) :
    Dated x (first q v) := by
  obtain ⟨r,g,f⟩ := h.station
  rw [frameAt,seen,(f v).eq] at e
  have a (m : Nat) : ∃y,LeftOf x y (13+↑m) ∧ Dated y (first q v) := by
    obtain ⟨y,i,d⟩ := fill e g m
    exact ⟨_,d,comparable i⟩
  cases b : first q v with
  | some i =>
    obtain ⟨_,y,z⟩ := a (date i)
    rw [b] at z
    exact y.align z
  | none =>
    have c (j : Nat) : beat x j=true := by
      obtain ⟨_,y,z⟩ := a (2*j+1)
      rw [b] at z
      rw [beat,y.propagate _ _ (by omega)]
      exact z.2.1 j
    refine ⟨?_,c,?_⟩
    · rintro ⟨t,s⟩
      obtain ⟨_,y,z⟩ := a t
      rw [b] at z
      exact z.1 ⟨t,(y.received (by omega)).mp s⟩
    rintro ⟨t,p⟩
    exact Bool.false_ne_true ((adjacent p).symm.trans (c _))

theorem beyond {u : Word} {s : Nat} (h : u.length<s/20) :
    16≤site s u ∧ 14≤testSite s u := by
  unfold site testSite readTime;omega

end Rule30.ForwardLoom.Seam
