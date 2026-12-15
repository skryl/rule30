import Rule30.CompassBellCrestChainOrbit

/-!
Only the first two input symbols are nonzero. The first supports
the silent growing branch. At the first admitted depth the second
appears at the detector. Neither d nor a sampling time is supplied
to that detector.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Chain
open Plan (Target)
open Aligned (line route lines select residue originPhase)
open Queue.Flare (first)

def date (d : Nat) := 11+286*((d+2)*d+1)

private theorem noExtra (p : Target) (r : p.Phase) (d : Nat) (q : p.Phase) (n : Nat) :
    true∉select p r d q (List.replicate n false) := by
  rw [Aligned.signal,zeros]
  simp

theorem leading (d : Nat) :
    (line (table d) (seed d true) d)[0]?=some false ∧
    (line (table d) (seed d true) d)[1]?=some true := by
  have h : true∈line (table d) (seed d true) d :=
    (Aligned.selected ..).mpr ((Aligned.comparison _ (aligned d) ..).mpr
      ⟨d,Nat.le_refl _,(hit d).2⟩)
  have e : true∉line (table d) (seed d false) d := by
    rw [Aligned.selected,Aligned.comparison _ (aligned d)]
    rintro ⟨j,_,m⟩
    exact quiet d j m
  rw [line,size,seed,select,select,List.mem_cons,List.mem_cons] at h e
  rw [line,size,seed,select,select]
  have a := noExtra (table d) (residue (table d) (d+2)) d
    ((table d).inc ((table d).inc (zero d))) d
  let p := table d
  let r := residue p (d+2)
  have u : route p r d (zero d)=false := by
    rw [←Bool.not_eq_true]
    intro z
    exact e (.inl (by rw [z];rfl))
  have v : route p r d (p.inc (zero d))=true := by
    rcases h with q|q|q
    · exact False.elim (e (.inl q))
    · exact (show ∀ x : Bool,true=(if x then true else false) → x=true by decide) _ q
    exact False.elim (a q)
  change some (if route p r d (zero d) then true else false)=some false ∧
    some (if route p r d (p.inc (zero d)) then true else false)=some true
  rw [u,v]
  exact ⟨rfl,rfl⟩

theorem signal (d : Nat) :
    let x := (Aligned.code (table d)).row (seed d true)
    Early.First x 9 (date d) ∧ first x (date d+29) := by
  obtain ⟨i,h,l,_,q,u⟩ := Aligned.interval (p:=table d) (w:=seed d true) (aligned d) (hit d)
  let m := (d+2)*d
  have v := leading d
  have a : d+1≤(table d).prog.size := by change d+1≤d+2;omega
  obtain ⟨w,f⟩ := Aligned.lead (table d) (seed d true) a
  rw [Aligned.lines] at f
  have n : (lines (table d) (seed d true) d).length=m := by
    rw [Aligned.length,size]
  have z (k : Nat) (b : k<2) :
      (Aligned.diagram (table d) (seed d true))[m+k]?=
      (line (table d) (seed d true) d)[k]? := by
    rw [Aligned.diagram,f,List.getElem?_append_left (by
      rw [List.length_append,n,Aligned.single,size];omega),
      List.getElem?_append_right (by omega),n,Nat.add_sub_cancel_left]
  have b : m≤i := by
    rw [Aligned.elapsed,Aligned.stride,size,Nat.max_eq_right (by omega),Nat.mul_assoc] at l
    unfold m;omega
  have c := h.le ((z 1 (by decide)).trans v.2)
  have g : i≠m := by
    rintro rfl
    have t := h.1
    rw [←Nat.add_zero m,z 0 (by decide),v.1] at t
    contradiction
  have x : i=m+1 := by omega
  change Early.First _ _ (11+286*(m+1)) ∧ first _ (11+286*(m+1)+29)
  rw [←x,show 11+286*i+29=40+286*i by omega]
  exact ⟨q,u⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Chain
