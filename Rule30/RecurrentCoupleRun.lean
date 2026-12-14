import Rule30.RecurrentCoupleCheck

/-!
A chain of contacts. Each result sets the two cells presented to
the next one. All four settings of each pair work, even when a
separate change inverts the result itself.
-/
namespace Rule30.Recurrent.Couple
open Rule30.Packet Routing Routing.Op

theorem away (x : Row) (e h : Pair) (r : Bool) (i : Int) (hi : i < 0) :
    run (emit x e h r) 2 (i-12) = frame x 2 i := by
  change run (emit x e h r) 2 (i-12) = run x (24+2) (i-12)
  rw [run_add]
  apply light_cone
  intro j _ hj
  rw [emit,show Dual.mark (run (copy x e h) 17) 62 r j = run (copy x e h) 17 j by
    cases r
    · rfl
    · exact if_neg (by omega : j ≠ 62)]
  rw [show (24:Nat)=7+17 by rfl,run_add]
  apply light_cone
  intro k _ hk
  rw [copy,outside _ _ _ _ (by omega),show (7:Nat)=3+4 by rfl,run_add]
  apply light_cone
  intro z _ hz
  rw [first,outside _ _ _ _ (by omega)]

variable {x : Row} {g : Bool}

theorem returned (a : Ready x (label g)) (e h : Pair) (r : Bool) :
    Ready (settled x e h r) (label (!(logic g e h r))) := by
  have prev : LeftEq (fun i => run (emit x e h r) 2 (i-12)) ground :=
    fun i hi => (away _ _ _ _ _ hi).trans (field a.base 2 i hi)
  have eq : frame (fun i => run (emit x e h r) 2 (i-12)) 30 = settled x e h r := by
    funext j
    unfold frame settled
    rw [translate,← run_add]
    congr 1
    omega
  refine ⟨?_,packet a _ _ _⟩
  rw [← eq]
  exact field prev _

def Good (n : Nat) := 32 ≤ n ∧ n%8 = 4

def advanceRow (z : Row) (n : Nat) : Row :=
  fun i => run z (13*n-24) (i-6*(n:Int))

theorem relay (a : Ready x (label g)) (e h : Pair) (r : Bool)
    {n : Nat} (ok : Good n) :
    Ready (advanceRow (emit x e h r) n) (label (emit x e h r 62)) := by
  have l := ok.1
  have t := ok.2
  have u := (returned a e h r).after (n-32)
  have step (b : Bool) : advance (label (!b)) (n-32) = label b := by
    cases b <;> apply Fin.ext <;> simp [label,advance] <;> omega
  have eq : advanceRow (emit x e h r) n = frame (settled x e h r) (n-32) := by
    funext i
    unfold advanceRow frame settled
    rw [translate,← run_add]
    congr 1 <;> omega
  rw [step,raw_result a,← answer a] at u
  rwa [eq]

theorem ordinary (x : Row) {n : Nat} (ok : Good n) :
    advanceRow (emit x quiet quiet false) n = frame x n := by
  have := ok.1
  funext i
  change run (run (run (run x 3) 4) 17) (13*n-24) (i-6*(n:Int)) = _
  rw [← run_add,← run_add,← run_add,frame]
  congr 1
  omega

theorem causal (a : Ready x (label g)) (e h : Pair) (r : Bool)
    {n : Nat} (ok : Good n) :
    let z := emit x e h r
    let y := advanceRow z n
    pair (run y 2) 71 = (true,false) ∧
    pair (run y 2) 73 = (!(z 62),false) ∧
    pair (run y 3) 72 = (z 62,!(z 62)) := by
  have b := relay a e h r ok
  have f := written b quiet
  simp only [quiet,both,source,Bool.xor_false] at f
  exact ⟨(preloads b).1,(preloads b).2,f⟩

theorem quiet_copy (x : Row) : copy x quiet quiet = run x 7 := by
  change run (run x 3) 4 = _
  rw [← run_add]

theorem quiet_emit (x : Row) : emit x quiet quiet false = run x 24 := by
  change run (copy x quiet quiet) 17 = _
  rw [quiet_copy,← run_add]

theorem continues (a : Ready x (label g)) {n : Nat} (ok : Good n) :
    Ready (frame x n) (label (!g)) := by
  have z := relay a quiet quiet false ok
  rwa [ordinary _ ok,answer a,← raw_result a,natural] at z

end Rule30.Recurrent.Couple
