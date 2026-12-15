import Rule30.DoubleTapeThreeOverlap

/-!
At no other tick does any of the three incoming cards appear at
the same position. A fixed contiguous detector can therefore choose
any key and state and recognize precisely those returns, forever.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
open Ruler
set_option Elab.async false

variable {x : Row} {k r : Key} {q z : State} {i t : Nat} {s : Script}

def Present (x : Row) (t : Nat) :=
  ∀ j : Int, -406≤j → j< -399 → frame x t j=stock t j

theorem Drive.early (d : Drive x k) (le : t≤134) : Present x t := by
  intro j lo hi
  rw [shield.high _ _ _ lo,←Nat.zero_add t,←phase,Nat.zero_add]
  exact light_cone (fun _ _ _ => d.pre _ (by omega))

theorem Drive.during (d : Drive x k) (h : Mode x q) (le : t≤303) : Present x t := by
  by_cases early : t≤134
  · exact d.early early
  have b (k : Key) (q : State) :
      303<lag k q+10*(rounds k q-2) ∧
      -399≤ -406+(start k q:Int)-9*↑(rounds k q-2:Nat)+2 := by decide +revert +kernel
  have u := (params k q).1
  obtain ⟨a,g⟩ := b k q
  intro j lo hi
  have v := ((d.first h).1.right (rounds k q-2)).2 (t-lag k q) (by omega) j (by omega)
  rwa [←Ruler.add,show lag k q+(t-lag k q)=t by omega,←shield.high _ _ _ lo] at v

private theorem signature (u : Fin 101) :
    (∀ j : Fin 7, bit (-311+j.val+11*u.val)=bit (-311+j.val+u.val)) → u.val=0 := by
  decide +revert +kernel

theorem Present.gap (p : Present x t) (le : t≤303) (d : Drive (run x t) r) : t%101=0 := by
  apply signature ⟨t%101,by omega⟩
  intro i
  have v := p (-406+i.val) (by omega) (by omega)
  rw [frame,d _ (by omega) (by omega),card,if_pos (by omega),stock,stock] at v
  dsimp only
  exact (bit.same (j:=95+(-406+i.val)+11*t) (by omega)).trans
    (v.symm.trans (bit.same (by omega)))

theorem Live.quiet (h : Live x s i q) (pos : 0<t) (lt : t<404) : ¬Drive (run x t) r := by
  intro d
  by_cases early : t≤303
  · have a := (h.lower.drive.during h.2 early).gap early d
    let u : Fin 3 := ⟨t/101-1,by omega⟩
    have eq : 101*(u.val+1)=t := by dsimp [u];omega
    have v := h.lower.drive.offset (r:=r) h.2 u
    exact v (by rwa [eq])
  have e := h.next.lower.drive
  rw [show 404=t+(404-t) by omega,run_add] at e
  have v := (d.early (t:=404-t) (by omega)).gap (by omega) e
  omega

theorem Live.clock (h : Live x s 0 q) :
    Drive (run x t) r ↔ ∃ n, t=404*n ∧ s n=r := by
  constructor
  · intro d
    have a := h.advance (t/404)
    by_cases z : t%404=0
    · have eq : t=404*(t/404) := by omega
      refine ⟨_,eq,a.lower.drive.control.symm.trans ?_⟩
      rw [←eq,d.control]
    apply False.elim
    apply a.quiet (r:=r) (t:=t%404) (by omega) (by omega)
    rwa [←run_add,show 404*(t/404)+t%404=t by omega]
  rintro ⟨n,rfl,rfl⟩
  exact (h.advance n).lower.drive

def mark (k : Key) (z : State) : Row := fun i =>
  if i< -2 then card k i else (raw z).testBit (i+2).toNat

def alarm (k : Key) (z : State) : Detector :=
  ⟨-406,List.ofFn (fun i : Fin (404+width z) => mark k z (-406+i.val)),by simp⟩

theorem alarm.hit :
    (alarm k z).fires x ↔ Drive x k ∧ Fits x (-2) (width z) (raw z) := by
  constructor
  · intro f
    have eq (j : Int) (lo : -406≤j) (hi : j< -2+↑(width z)) :
        x j=mark k z j := by
      have v := f ⟨(j+406).toNat,by simp [alarm];omega⟩
      simp only [alarm,List.get_eq_getElem,List.getElem_ofFn] at v
      rwa [show (-406:Int)+↑(j+406).toNat=j by omega] at v
    constructor
    · intro i lo hi
      rw [eq i lo (by omega),mark,if_pos hi]
    intro i hi
    rw [eq _ (by omega) (by omega),mark,if_neg (by omega),show (-2+↑i+2:Int).toNat=i by omega]
  rintro ⟨d,w⟩ j
  have v := j.isLt
  simp only [alarm,List.length_ofFn] at v
  simp only [alarm,List.get_eq_getElem,List.getElem_ofFn,mark]
  split
  · exact d _ (by omega) (by omega)
  have a := w (j.val-404) (by omega)
  rwa [show (-2:Int)+↑(j.val-404:Nat)= -406+↑j.val by omega,
    show j.val-404=(-406+↑j.val+2:Int).toNat by omega] at a

theorem Mode.unique (h : Mode x q) (f : Fits x (-2) (width z) (raw z)) : q=z := by
  have mismatch (a b : State) : a≠b →
      ¬∀ i : Fin 10, i.val<width a → i.val<width b →
        (raw a).testBit i.val=(raw b).testBit i.val := by decide +revert +kernel
  exact Decidable.byContradiction fun ne => mismatch q z ne
    (fun i hi hj => (h.now i.val hi).symm.trans (f i.val hj))

theorem Live.detect (h : Live x s 0 q) (k : Key) (z : State) (t : Nat) :
    (alarm k z).fires (run x t) ↔ ∃ n, t=404*n ∧ s n=k ∧ state s q n=z := by
  rw [alarm.hit,h.clock]
  constructor
  · rintro ⟨⟨n,rfl,e⟩,f⟩
    exact ⟨n,rfl,e,(h.advance n).2.unique f⟩
  rintro ⟨n,rfl,e,rfl⟩
  exact ⟨⟨n,rfl,e⟩,(h.advance n).2.now⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
