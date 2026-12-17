import Rule30.PentaTollSwiftBootSoloRippleStrip

/-! If the binary increment queue stays ordered, its continuation
flags include arbitrarily long high runs ending low. A finite
prefix gives a witness against any proposed period. Each one of
the thirteen raw columns and the remote pickup must then be
aperiodic. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse.Ripple
open Eye (Changing Aperiodic)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

variable {x : Row} {w rest : List Bool}

theorem lastFlag (v : Valid x (code w++rest) w.length) (i : Nat) (l : i<w.length) :
    marker x i=false ↔ i+1=w.length := by
  induction w generalizing x rest i with
  | nil => contradiction
  | cons b bs ih =>
    obtain ⟨_,f,t⟩ := digit b bs bs.length v
    cases i with
    | zero => rw [marker,first,f];cases bs <;> simp
    | succ i =>
      rw [marker,advance,←marker,ih t _ (by simpa using l),List.length_cons]
      omega

theorem oneWord (h : Active x) (q : x 5=true) (e : w≠[]) (n : Nat)
    (v : Valid x (code w) (time w (n+1))) (i : Nat) (l : i<(digits w n).length) :
    marker x (time w n+i)=false ↔ i+1=(digits w n).length := by
  obtain ⟨s,t⟩ := (compose x (code w) (time w n) (digits w n).length).2.2.mp v
  rw [(boundary h q e n s).2.2] at t
  rw [marker,(compose x [] (time w n) i).1]
  exact lastFlag (rest:=[]) (w:=digits w n) (by simpa using t) _ l

theorem mismatch (h : Active x) (q : x 5=true) (e : w≠[]) (m r : Nat) (p : 0<r)
    (v : Valid x (code w) (time w (2^(m+r)+1))) :
    ∃j,m≤j ∧ marker x (j+r)=false ∧ marker x j=true := by
  let n := 2^(m+r)
  let d := (digits w n).length
  have u : m+r<d := unbounded w _
  have f (i : Nat) (l : i<d) := oneWord h q e n v i l
  let j := time w n+(d-1-r)
  refine ⟨j,by unfold j;omega,?_,?_⟩
  · rw [show j+r=time w n+(d-1) by unfold j;omega]
    exact (f _ (by omega)).mpr (by change _=d;omega)
  cases g : marker x j with
  | true => rfl
  | false =>
    have k : d-1-r+1=d := (f _ (by omega)).mp g
    omega

theorem variableFlags (h : Active x) (q : x 5=true) (e : w≠[])
    (v : ∀n,Valid x (code w) n) : Aperiodic (marker x) := by
  intro m r p
  obtain ⟨j,l,a,b⟩ := mismatch h q e m r p (v _)
  exact ⟨j,l,by rw [a,b];decide⟩

theorem changes (h : Active x) (v : Aperiodic (marker x)) (i : Site) :
    Changing x (position i) := by
  apply Classical.byContradiction
  intro z
  obtain ⟨m,r,p,c⟩ := Eye.steady z
  obtain ⟨j,l,f⟩ := v m r p
  have k (d : Nat) :
      run x (139074*(j+r)+69537+d) (position i)=run x (139074*j+69537+d) (position i) := by
    rw [show 139074*(j+r)+69537+d=139074*j+69537+d+r*139074 by omega]
    exact c.multiply 139074 _ (by omega)
  exact f (by rw [siteAt h _ i,siteAt h _ i,k,k])

theorem columns (h : Active x) (q : x 5=true) (e : w≠[]) (v : ∀n,Valid x (code w) n) :
    (∀i : Int,-6≤i → i≤6 → Changing x i) ∧ Changing x 220 ∧
    (∀i : Int,-6≤i → Changing x i ∨ Changing x (i+1)) := by
  have u := variableFlags h q e v
  have a (i : Int) (l : -6≤i) (g : i≤6) : Changing x i := by
    let k : Site := ⟨(i+6).toNat,by omega⟩
    have p : position k=i := by change (↑(i+6).toNat:Int)-6=i;omega
    rw [←p]
    exact changes h u k
  refine ⟨a,?_,fun _ l=>(a (-6) (by decide) (by decide)).pair l⟩
  apply u.unsample 69193 0 139074 (by decide)
  intro j _
  exact remote h j

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse.Ripple
