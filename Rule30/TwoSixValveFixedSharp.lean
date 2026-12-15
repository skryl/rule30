import Rule30.TwoSixValveFixedWire

/-!
Sharpness for this encoding. Any contiguous stationary pattern
reporting the (1,0) halt at tick seven and staying silent on
nonhalting Boolean inputs needs at least five sites. This
includes detectors placed outside the chosen control region.
-/
namespace Rule30.Two.Six.Valve.Rotor.Fixed
open Packet (evolve)

theorem same (j : Int) (l : j≠8) : source 1 0 j=source 0 0 j := by
  rw [source,source,layout,layout]
  by_cases a : j<0
  · rw [if_pos a,if_pos a]
  rw [if_neg a,if_neg a]
  by_cases b : j<32
  · rw [if_pos b,if_pos b]
    have g := literals true false (fun _ => false) j
    rw [if_neg l] at g
    by_cases e : j=4
    · subst j;decide
    rw [if_neg e,seed,seed,if_neg a,if_neg a] at g
    exact g
  rw [if_neg b,if_neg b]
  have h : Nat.log2 1<1 := (Nat.log2_lt (by decide)).mpr (by decide)
  simp [word,width,field,show Nat.log2 1=0 by omega]

private def witness (s : Fin 18) : Nat × Nat × Nat :=
  [(0,0,1),(0,0,3),(0,0,3),(0,0,7),(0,0,0),(0,0,7),(0,0,4),
   (0,0,4),(1,1,9),(0,1,5),(0,1,19),(0,0,9),(0,0,9),(0,0,12),
   (0,0,4),(0,0,4),(1,1,7),(1,1,7)][s.val]!

private def seen (x y t s i : Nat) :=
  (evolve (control (positive x) (positive y)) t).testBit (22+s+i-t)

private theorem compare (s : Fin 18) :
    let (x,y,t) := witness s
    (x≤1 ∧ y≤1 ∧ ¬(0<x ∧ y=0)) ∧ t≤19 ∧ t+s.val≤30 ∧
      ∀ i : Fin 4, seen 1 0 7 s.val i.val=seen x y t s.val i.val := by
  decide +revert +kernel

private theorem at_site (x y : Nat) (s : Fin 18) (i : Fin 4) {t : Nat}
    (a : t≤19) (b : t+s.val≤30) :
    run (source x y) t (-2+s.val+i.val)=seen x y t s.val i.val := by
  have g := (front x y).region.after (m:=56-2*t) t (by omega)
    (22+s.val+i.val-t) (by omega)
  rw [seen,g]
  congr 1;omega

theorem minimum {d : Detector} (hit : d.fires (run (source 1 0) 7))
    (quiet : ∀ x y, (x≤1 ∧ y≤1 ∧ ¬(0<x ∧ y=0)) → ¬d.eventually (source x y)) :
    5≤d.pattern.length := by
  by_cases l : 5≤d.pattern.length
  · exact l
  exfalso
  by_cases near : -2≤d.start ∧ d.start≤15
  · let s : Fin 18 := ⟨(d.start+2).toNat,by omega⟩
    obtain ⟨x,y,t,e⟩ : ∃ x y t, witness s=(x,y,t) := ⟨_,_,_,rfl⟩
    have h := compare s
    rw [e] at h
    dsimp only at h
    refine quiet x y h.1 ⟨t,?_⟩
    intro j
    let i : Fin 4 := ⟨j.val,by omega⟩
    have g : d.start+j.val= -2+s.val+i.val := by simp only [s,i];omega
    have q := (at_site x y s i h.2.1 h.2.2.1).trans ((h.2.2.2 i).symm.trans
      (at_site 1 0 s i (t:=7) (by decide) (by omega)).symm)
    rw [←g] at q
    exact q.trans (hit j)
  refine quiet 0 0 (by omega) ⟨7,?_⟩
  intro j
  have g : run (source 1 0) 7 (d.start+j.val)=run (source 0 0) 7 (d.start+j.val) :=
    light_cone (fun i a b => same i (by omega))
  exact g.symm.trans (hit j)

end Rule30.Two.Six.Valve.Rotor.Fixed
