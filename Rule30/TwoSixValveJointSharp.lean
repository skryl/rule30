import Rule30.TwoSixValveJointSimulation

/-!
Every stationary word of length at most three reported at the
(1,0) halt also occurs on the (0,0) nonhalting row at the same
position. The two entire inputs differ at just one site.
-/
namespace Rule30.Two.Six.Valve.Rotor.Joint
open Packet (evolve)

theorem literals (x y : Bool) (j : Fin 64) :
    (code x y).testBit j.val=
    if j.val=11 then x else if j.val=13 then y else (code false false).testBit j.val := by
  decide +revert +kernel

theorem same (j : Int) (l : j≠11) : source 1 0 j=source 0 0 j := by
  rw [source,source]
  by_cases a : j<0
  · rw [if_pos a,if_pos a]
  rw [if_neg a,if_neg a]
  by_cases b : j<64
  · rw [if_pos b,if_pos b]
    let i : Fin 64 := ⟨j.toNat,by omega⟩
    have k := literals true false i
    have h := literals false false i
    rw [if_neg (show i.val≠11 by change j.toNat≠11;omega)] at h k
    exact k.trans h.symm
  rw [if_neg b,if_neg b]
  have h : Nat.log2 1<1 := (Nat.log2_lt (by decide)).mpr (by decide)
  simp [word,width,field,show Nat.log2 1=0 by omega]

private def witness (s : Fin 25) : Nat :=
  [7,7,7,7,11,11,4,4,25,25,10,4,10,6,7,2,2,2,18,18,5,5,0,18,18][s.val]!

private def seen (x : Bool) (t s i : Nat) :=
  (evolve (control x false) t).testBit (30+s+i-t)

private theorem compare (s : Fin 25) :
    witness s≤25 ∧ ∀ i : Fin 3,
      seen true 11 s.val i.val=seen false (witness s) s.val i.val := by
  decide +revert +kernel

private theorem at_site (x : Nat) (s : Fin 25) (i : Fin 3) {t : Nat} (a : t≤25) :
    run (source x 0) t (-2+s.val+i.val)=seen (positive x) t s.val i.val := by
  have g := (front x 0).region.after (m:=96-2*t) t (by omega)
    (30+s.val+i.val-t) (by omega)
  rw [seen]
  change _=(evolve (control (positive x) (positive 0)) t).testBit (30+s.val+i.val-t)
  rw [g]
  congr 1;omega

theorem minimum {d : Detector} (hit : d.fires (run (source 1 0) 11))
    (quiet : ¬d.eventually (source 0 0)) : 4≤d.pattern.length := by
  by_cases l : 4≤d.pattern.length
  · exact l
  exfalso
  by_cases near : -2≤d.start ∧ d.start≤22
  · let s : Fin 25 := ⟨(d.start+2).toNat,by omega⟩
    obtain ⟨a,b⟩ := compare s
    refine quiet ⟨witness s,?_⟩
    intro j
    let i : Fin 3 := ⟨j.val,by omega⟩
    have g : d.start+j.val= -2+s.val+i.val := by simp only [s,i];omega
    have q := (at_site 0 s i a).trans ((b i).symm.trans (at_site 1 s i (t:=11) (by decide)).symm)
    rw [←g] at q
    exact q.trans (hit j)
  refine quiet ⟨11,?_⟩
  intro j
  have g : run (source 1 0) 11 (d.start+j.val)=run (source 0 0) 11 (d.start+j.val) :=
    light_cone (fun i a b => same i (by omega))
  exact g.symm.trans (hit j)

end Rule30.Two.Six.Valve.Rotor.Joint
