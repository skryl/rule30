import Rule30.QuickLatch

/-!
The detector at index k checks a single contiguous pattern from
site 1 through site 42*k+9. This includes the clock signature as
well as the three physical cells carrying the sum.
-/
namespace Rule30.Quick.Priority

def lamp (k : Nat) : Detector :=
  ⟨1,List.ofFn (fun i : Fin (site k+1) =>
      if i.val<site k then wall 6 (site k-1-i.val) else true),by simp⟩

theorem lamp_iff (x : Row) (k : Nat) :
    (lamp k).fires x ↔
      (∀ i : Nat, i<site k → x (1+↑i)=wall 6 (site k-1-i)) ∧ x (↑(site k)+1)=true := by
  have e : (lamp k).fires x ↔ ∀ i : Fin (site k+1), x (1+↑i.val)=
      (if i.val<site k then wall 6 (site k-1-i.val) else true) := by
    constructor
    · intro h i
      have q := h ⟨i.val,by simpa only [lamp,List.length_ofFn] using i.isLt⟩
      simpa only [lamp,List.get_eq_getElem,List.getElem_ofFn] using q
    intro h i
    have q := h ⟨i.val,by simpa [lamp] using i.isLt⟩
    simpa only [lamp,List.get_eq_getElem,List.getElem_ofFn] using q
  rw [e]
  constructor
  · intro p
    exact ⟨fun i hi => by simpa only [hi,if_true] using p ⟨i,by omega⟩,
      by simpa [Int.add_comm] using p ⟨site k,by omega⟩⟩
  rintro ⟨p,q⟩ i
  split
  · exact p _ (by omega)
  rw [show i.val=site k by omega,Int.add_comm]
  exact q

private def sign (later : Bool) (u : Nat) := wall 6 ((if later then 49 else 7)-u)

private theorem mask {x : Row} {k j : Nat} (p : (lamp k).fires x) (l : j≤k)
    (u : Fin 8) : x (↑(base j)+(1+↑u.val))=sign (decide (j<k)) u.val := by
  rw [show (↑(base j):Int)+(1+↑u.val)=1+↑(base j+u.val:Nat) by omega,
    ((lamp_iff x k).mp p).1 _ (by unfold site base;omega)]
  by_cases e : j<k
  · rw [sign,decide_eq_true e,if_pos rfl,wall,wall,
      show slot (site k-1-(base j+u.val))=slot (49-u.val) by
        unfold slot site base;rw [if_neg (by omega),if_neg (by omega)];omega]
  rw [sign,decide_eq_false e,if_neg (by decide),
    show site k-1-(base j+u.val)=7-u.val by unfold site base;omega]

private theorem avoid : ∀ d : Fin 8,
    (¬∀ u : Fin 8, wall d.val (49-u.val)=sign false u.val) ∧
    (¬∀ u : Fin 8, wall d.val (7-u.val)=sign true u.val) := by decide +kernel

private theorem early : ∀ d : Fin 21,
    (¬∀ u : Fin 8, (Route.sweep seed d.val).testBit u.val=sign true u.val) ∧
    ((∀ u : Fin 8, (Route.sweep seed d.val).testBit u.val=sign false u.val) → d.val=19) := by
  decide +kernel

private theorem watch : ∀ d : Fin 4,
    ¬∀ u : Fin 8, Watched.wall d.val (1+↑u.val)=sign false u.val := by decide +kernel

variable {f : Nat → Bool} {k j : Nat}

theorem First.wrong (h : First f k) (a : j≠k) (t : Nat) :
    ¬(lamp j).fires (run (wire f) t) := by
  intro p
  have e : decide (j<j)=false := by simp
  by_cases lo : t<21
  · by_cases lt : j<k
    · apply watch ⟨t%4,by omega⟩
      intro u
      have r := mask p (Nat.le_refl _) u
      let i : Int := ↑(base j)+(1+↑u.val)-↑(base k)
      have m : i≤0 := by unfold i base;omega
      rw [e,show (↑(base j):Int)+(1+↑u.val)=↑(base k)+i by unfold i;omega,
        h.start t (by omega) _ (by omega),Watched.left _ _ m,
        Watched.wall,show i%7=(1+(↑u.val:Int))%7 by unfold i base;omega] at r
      simpa only [Watched.wall,Nat.mod_mod] using r
    apply (early ⟨t,lo⟩).1
    intro u
    have r := mask p (show k≤j by omega) u
    rw [decide_eq_true (by omega : k<j),h.start t (by omega) _ (by omega),
      Watched.right] at r
    exact r
  obtain ⟨d,rfl⟩ : ∃ d : Nat,t=21+d := ⟨t-21,by omega⟩
  by_cases lt : j<k
  · apply (avoid ⟨d%8,by omega⟩).1
    intro u
    have r := mask p (Nat.le_refl _) u
    let i : Int := ↑(base j)+(1+↑u.val)-↑(site k)
    have m : i≤0 := by unfold i site base;omega
    rw [e,show (↑(base j):Int)+(1+↑u.val)=↑(site k)+i by unfold i;omega,
      h.left d _ m,wall,show slot (-i).toNat=slot (49-u.val) by
        unfold i slot site base;rw [if_neg (by omega),if_neg (by omega)];omega] at r
    exact r
  apply (avoid ⟨d%8,by omega⟩).2
  intro u
  have r := mask p (show k≤j by omega) u
  rw [decide_eq_true (by omega : k<j),
    show (↑(base k):Int)+(1+↑u.val)=↑(site k)+(↑u.val-7) by unfold site;omega,
    h.left d _ (by omega),show (-(↑u.val-7):Int).toNat=7-u.val by omega] at r
  exact r

theorem First.before (h : First f k) (t : Nat) (ht : t<21)
    (p : (lamp k).fires (run (wire f) t)) : t=19 := by
  apply (early ⟨t,ht⟩).2
  intro u
  have r := mask p (Nat.le_refl _) u
  rw [decide_eq_false (by omega : ¬k<k),h.start t (by omega) _ (by omega),
    Watched.right] at r
  exact r

private theorem align (i : Int) (hi : i≤0) : Watched.wall 19 i=wall 6 (8-i).toNat := by
  have a : ∀ u : Fin 7, (Watched.trace u.val).testBit 3=wall 6 (8+(7-u.val)%7) := by
    decide +kernel
  rw [Watched.wall,show 19%4=3 by decide,a ⟨(i%7).toNat,by omega⟩,wall,wall,
    show slot (8+(7-(i%7).toNat)%7)=slot (8-i).toNat by
      unfold slot;rw [if_neg (by omega),if_neg (by omega)];omega]

theorem First.on (h : First f k) : (lamp k).fires (run (wire f) 19) := by
  rw [lamp_iff]
  constructor
  · intro i hi
    let v : Int := 1+↑i-↑(base k)
    have m : v≤8 := by unfold v;unfold site at hi;omega
    rw [show (1:Int)+↑i=↑(base k)+v by unfold v;omega,h.start _ (by decide) _ (by omega),
      show site k-1-i=(8-v).toNat by unfold v site;omega]
    by_cases a : v≤0
    · rw [Watched.left _ _ a,align _ a]
    have a := (show ∀ u : Fin 9, Watched.state 19 (Route.sweep seed 19) u.val=
        wall 6 (8-(↑u.val:Int)).toNat by decide +kernel) ⟨v.toNat,by omega⟩
    rw [show (↑v.toNat:Int)=v by omega] at a
    exact a
  rw [show (↑(site k):Int)+1=↑(base k)+9 by unfold site;omega,h.start _ (by decide) _ (by decide)]
  rfl

end Rule30.Quick.Priority
