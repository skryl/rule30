import Rule30.DoubleTemporal

/-!
At every enabled pulse the two flag wires return one site to the
right after three ticks. The joint test controls both returned wires.
Changing the cell which holds that test after one tick changes both
wires and the later answer at the original test site.
-/
namespace Rule30.Double
open Rotor.Front.Pair.Compass

namespace Pulse

/-- The alternating pairs keep their rightmost high for another
nine ticks. This synchronizes a sixth pair before the report. -/
theorem sixth_pair {y : Row} (h : ∀ k<45, run y k 0=true) :
    run y 55 11=false ∧ run y 55 12=true := by
  have pinned (t i : Nat) (l : t<i) (u : i≤10) :
      run y (45+t) i=decide (i%2=0) := by
    induction t generalizing i with
    | zero =>
      have a := five_pairs h ((i-1)/2) 45 (by omega) (by decide)
      by_cases e : i%2=0
      · rw [decide_eq_true e,show (↑i:Int)=2*↑((i-1)/2:Nat)+2 by omega]
        exact a.2
      rw [decide_eq_false e,show (↑i:Int)=2*↑((i-1)/2:Nat)+1 by omega]
      exact a.1
    | succ t ih =>
      rw [Nat.add_succ,run,step,localRule,show (↑i:Int)-1=↑(i-1:Nat) by omega,
        ih (i-1) (by omega) (by omega),ih i (by omega) u]
      by_cases e : i%2=0
      · rw [decide_eq_true e,decide_eq_false (show ¬(i-1)%2=0 by omega)]
        rfl
      rw [show (↑i:Int)+1=↑(i+1:Nat) by omega,ih (i+1) (by omega) (by omega),
        decide_eq_false e,decide_eq_true (show (i-1)%2=0 by omega),
        decide_eq_true (show (i+1)%2=0 by omega)]
      rfl
  apply Center.reset (x:=y) (i:=10) 46
  intro k hk
  rw [show 46+k=45+(k+1) by omega]
  exact pinned _ 10 (by omega) (by decide)

/-- Override just the first answer, leaving the rest of the first
successor row intact. -/
def drive (x : Row) (r : Bool) : Row := fun i => if i=9 then r else Rule30.step x i

/-- The returned pair consists of the input wires in reverse order
XORed with the actual level on the first gate. -/
theorem relay {x : Row} (a : x 6=false) (b : x 7=true) (c : x 8=false)
    (d : x 11=false) (e : x 12=true) (active : x 9=false ∨ x 10=false) (r : Bool) :
    let y := drive x r
    run y 1 10=(!r) ∧ run y 2 9=(!(r ^^ x 9)) ∧
    run y 2 10=(r ^^ x 10) ∧ run y 2 11=(r ^^ x 9) := by
  let y := drive x r
  have h7 : y 7=true := by change (x 6 ^^ (x 7 || x 8))=true; rw [a,b,c]; rfl
  have h8 : y 8=(!x 9) := by
    change (x 7 ^^ (x 8 || x 9))=_
    rw [b,c]; cases x 9 <;> rfl
  have h9 : y 9=r := rfl
  have h10 : y 10=(x 9 ^^ x 10) := by
    change (x 9 ^^ (x 10 || x 11))=_
    rw [d];simp
  have h11 : y 11=(!x 10) := by
    change (x 10 ^^ (x 11 || x 12))=_
    rw [d,e]; cases x 10 <;> rfl
  have h12 : y 12=true := by change (x 11 ^^ (x 12 || x 13))=true; rw [d,e];rfl
  have s8 : run y 1 8=localRule (y 7) (y 8) (y 9) := rfl
  have s9 : run y 1 9=localRule (y 8) (y 9) (y 10) := rfl
  have s10 : run y 1 10=localRule (y 9) (y 10) (y 11) := rfl
  have s11 : run y 1 11=localRule (y 10) (y 11) (y 12) := rfl
  have s12 : run y 1 12=(!y 11) := by
    change (y 11 ^^ (y 12 || y 13))=_
    rw [h12]; cases y 11 <;> rfl
  have next (i : Int) : run y 2 i=localRule (run y 1 (i-1)) (run y 1 i) (run y 1 (i+1)) := rfl
  change run y 1 10=(!r) ∧ run y 2 9=_ ∧ run y 2 10=_ ∧ run y 2 11=_
  rw [next,next,next]
  change run y 1 10=_ ∧ localRule (run y 1 8) (run y 1 9) (run y 1 10)=_ ∧
    localRule (run y 1 9) (run y 1 10) (run y 1 11)=_ ∧
    localRule (run y 1 10) (run y 1 11) (run y 1 12)=_
  rw [s8,s9,s10,s11,s12,h7,h8,h9,h10,h11,h12]
  revert active
  cases x 9 <;> cases x 10 <;> cases r <;> decide

/-- A physical copy of both flag wires. The first answer controls
all four later readings in the sense of a one-cell intervention. -/
structure Feedback (x : Row) : Prop where
  first : run x 1 9=(x 9 || x 10)
  inverted : run x 2 10=(!(run x 1 9))
  later : run x 3 9=(!x 10)
  copy : run x 3 10=x 9 ∧ run x 3 11=x 10
  sensitive :
    let y := Switch.flip (run x 1) 9
    run y 1 10≠run x 2 10 ∧ run y 2 9≠run x 3 9 ∧
    run y 2 10≠run x 3 10 ∧ run y 2 11≠run x 3 11

theorem feedback_of {x : Row} {v : Nat} (r : Report x v) (nz : v≠0)
    (pair : x 11=false ∧ x 12=true) : Feedback x := by
  obtain ⟨h,f⟩ := r.enabled nz
  have p := (Four.Signed.alarm.iff _).mp h
  have active : x 9=false ∨ x 10=false := by
    rw [← f,flags] at nz
    revert nz
    cases x 9 <;> cases x 10 <;> decide
  have apply_gate := relay (x:=x) (p 6 (by decide)) (p 7 (by decide)) (p 8 (by decide))
    pair.1 pair.2 active
  have first : run x 1 9=(x 9 || x 10) := (gate h).1
  have swap : (run x 1 9 ^^ x 10)=x 9 ∧ (run x 1 9 ^^ x 9)=x 10 := by
    rw [first]
    revert active
    cases x 9 <;> cases x 10 <;> decide
  have ordinary : drive x (run x 1 9)=run x 1 := by
    funext i
    by_cases e : i=9
    · subst i; rfl
    rw [drive,if_neg e]; rfl
  have changed : drive x (!(run x 1 9))=Switch.flip (run x 1) 9 := by
    funext i
    by_cases e : i=9
    · subst i; rfl
    rw [drive,Switch.flip,if_neg e,if_neg e];rfl
  have ordinary_result := apply_gate (run x 1 9)
  have changed_result := apply_gate (!(run x 1 9))
  dsimp only at ordinary_result changed_result
  rw [ordinary,← run_add,← run_add] at ordinary_result
  rw [changed] at changed_result
  have sensitive : let y := Switch.flip (run x 1) 9
      run y 1 10≠run x 2 10 ∧ run y 2 9≠run x 3 9 ∧
      run y 2 10≠run x 3 10 ∧ run y 2 11≠run x 3 11 := by
    dsimp only
    obtain ⟨a,b,c,d⟩ := ordinary_result
    obtain ⟨u,v,w,z⟩ := changed_result
    change run _ 1 10≠run x (1+1) 10 ∧ run _ 2 9≠run x (1+2) 9 ∧
      run _ 2 10≠run x (1+2) 10 ∧ run _ 2 11≠run x (1+2) 11
    rw [a,b,c,d,u,v,w,z]
    cases run x 1 9 <;> cases x 9 <;> cases x 10 <;> decide
  rw [swap.1,swap.2] at ordinary_result
  exact ⟨first,ordinary_result.1,ordinary_result.2.1,ordinary_result.2.2,sensitive⟩

open Mask

/-- This argument only uses the pulse schedule. The choice of
controller and the earlier table fields are unrestricted. -/
theorem prepared (m : Table) (s : State) (w : Nat)
    (read : ∀ d, d<80+64*span m s → world w (-↑d) 0=sample (span m s) (tags m s) d)
    (nz : s.tag≠0) :
    world w (64*(-last m s)) 11=false ∧ world w (64*(-last m s)) 12=true := by
  have e := bounds (m:=m) (s:=s) (t:=0) (by rwa [atTime_zero])
  have a := span_eq m s
  let k := (last m s).toNat
  have le : k≤span m s := by unfold k;omega
  have tg : (tags m s k).val≠0 := by
    simpa only [tags,show last m s-↑k=0 by unfold k;omega,atTime_zero] using nz
  let y := world w (-↑(64*k+55:Nat))
  have high (i : Nat) (l : i<45) : run y i 0=true := by
    rw [show y=world w (-↑(64*k+55:Nat)) by rfl,world.after,
      show -(↑(64*k+55:Nat):Int)+↑i= -↑(64*k+(55-i):Nat) by omega,
      read _ (by omega),sample_at _ le (by omega)]
    simp [slot,show ¬55-i<11 by omega,tg,show 55-i<56 by omega]
  have pair := sixth_pair high
  unfold y at pair
  rw [world.after,show -(↑(64*k+55:Nat):Int)+↑(55:Nat)=64*(-last m s) by unfold k;omega] at pair
  exact pair

end Pulse

namespace Stored
open Mask
variable (m : Table) (s : State)

theorem feedback (nz : s.tag≠0) : Pulse.Feedback (install m s) :=
  Pulse.feedback_of ((stored m).now m s) nz
    (Pulse.prepared m s _ (fun _ l => sample m s l) nz)

theorem answers (nz : s.tag≠0) :
    (run (install m s) 1 9=false ↔ s.b=0 ∧ s.c=0) ∧
    (run (install m s) 3 9=false ↔ s.b=0 ∧ s.c≠0) ∧
    (run (install m s) 3 10=true ↔ s.b≠0 ∧ s.c=0) := by
  have h := feedback m s nz
  have a := (stored m).branch m s nz
  change (install m s 9=false ↔ s.b=0) ∧ (install m s 10=false ↔ s.c=0) ∧ _ at a
  rw [h.later,h.copy.1]
  refine ⟨a.2.2,?_⟩
  rw [ne_eq,State.tag_eq_zero] at nz
  simp only [ne_eq,← a.1,← a.2.1] at nz ⊢
  revert nz
  cases install m s 9 <;> cases install m s 10 <;> decide

end Stored
end Rule30.Double
