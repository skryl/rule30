import Rule30.TagRelayApexShuttlePair

/-! On XX the two records renew four pops at a time. At every ninth
renewal the same two-stage experiment is possible. The first change
is on a fresh digit of the ordinary orbit. The second is on a digit
created by the resulting growth. -/
namespace Rule30.TagRelay.Apex.Pin.Shuttle
open HiddenTile.Holly.Home.Sixteen (Nibble)
set_option Elab.async false

def roundTime (k : Nat) := 541959*(36*k)
def renewed (x : Row) (k : Nat) := run x (roundTime k)

theorem rotate_four (a b : Bool) (k : Nat) : pops (pair a b) (4*k)=pair a b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,pops_add,ih]
    cases a <;> cases b <;> rfl

theorem renew (k : Nat) : state 8 Serial.quiet (36*k)=8 := by
  have z : slot (36*k)=0 := by apply Fin.ext;change (36*k)%9=0;omega
  have p := ordinary (i:=8) rfl (36*k)
  rw [position,z,show fifo 0 8=pair false false from rfl] at p
  have q : pops (pair false false) (36*k)=pair false false := by
    rw [show 36*k=4*(9*k) by omega,rotate_four]
  have h := valid (i:=8) rfl (quiet _) (36*k)
  rw [Valid,z] at h
  exact (unique 0 _ _ h (show used 0 8=true by decide)).mp (p.trans q)

variable {x : Row}

theorem again (g : Prepared x 8) (k : Nat) : Prepared (renewed x k) 8 := by
  have r : Echo.Repeats program (36*k) := by
    intro n
    have h : slot (36*k+n)=slot n := by apply Fin.ext;change (36*k+n)%9=n%9;omega
    rw [program,program,h]
  have z := resume g Serial.quiet (36*k)
  rw [r.tape,renew,Serial.raw] at z
  exact ⟨z,g.2⟩

theorem quiet_sent (x : Row) (n : Nat) :
    Retry.delivered x Serial.quiet n=Retry.sent x Serial.quiet n := by
  rw [Spool.selected_value]
  exact (show ∀b : Bool,(none : Option Bool).getD b=b by decide +kernel) _

theorem provenance (g : Prepared x 8) (k : Nat) :
    run x (roundTime (k+1)+440031) 42512=true ∧
    run x (roundTime (k+1)+440031) 42512=
      !(run x (541959*(36*k+34)+440031) 42512) := by
  have v : Prepared (renewed x (k+1)) (initial true) := again g _
  have d := independent g (a:=false) (b:=false) rfl
    (e:=Serial.quiet) (fun _ _ => rfl) (36*k+34)
  have z : Retry.delivered x Serial.quiet (36*k+34)=Retry.sent x Serial.quiet (36*k+34) :=
    quiet_sent _ _
  have h := d.2.1
  rw [z,Retry.raw,show 36*k+34+2=36*(k+1) by omega] at h
  exact ⟨by rw [run_add];exact launch v,h⟩

theorem expanded (g : Prepared x 8) (k t : Nat) :
    Stamp.detector.fires (run (low (renewed x k)) t) ↔ ∃j,t=4979559+541959*j := by
  have h : Prepared (renewed x k) (initial true) := again g _
  rw [←started h,outcome h]
  constructor
  · rintro ⟨_,n,u,l⟩
    exact ⟨n-10,by omega⟩
  rintro ⟨j,rfl⟩
  exact ⟨rfl,10+j,by omega,by omega⟩

theorem two_choices (g : Prepared x 8) (k : Nat) :
    let y := renewed x k
    (∀j,low y j≠run x (roundTime k+440031) j ↔ j=42512) ∧
    (∀j,high y j≠run (low y) 1083918 j ↔ j=42512) ∧
    (∀t,Stamp.detector.fires (run (low y) t) ↔ ∃m,t=4979559+541959*m) ∧
    (∀t,¬Stamp.detector.fires (run (high y) t)) := by
  have h : Prepared (renewed x k) (initial true) := again g _
  dsimp only
  refine ⟨?_,single h,expanded g k,saved h⟩
  intro j
  rw [run_add]
  exact (initial_change h j).trans (and_iff_right rfl)

end Rule30.TagRelay.Apex.Pin.Shuttle
