import Rule30.DoubleRelaySteerTimeline

/-!
Site 19 and the tick-193 gate independently control the final C-zero
return. Each intervention eliminates the return forever. The earlier
tick-65 joint test is independently decisive for the same event.
-/
namespace Rule30.Double.Relay.Steer
open Rotor.Front.Pair.Compass
open Four.Signed (alarm)
open Switch (Strip)

def completed : Detector :=
  ⟨0,[true,true,true,false,false,true,false,true,false,true,false,true,true,true,false],by decide⟩

private def test (w : Nat) := ∀ i : Fin completed.pattern.length,
  w.testBit i.val=completed.pattern.get i

private theorem fired {x : Row} {w : Nat} (h : Strip x 0 w) :
    completed.fires x ↔ test w := by
  exact forall_congr' (fun i => by rw [show x (completed.start+i.val)=w.testBit i.val from h _])

private theorem needed {x : Row} (h : completed.fires x) : alarm.fires x := by
  intro i
  have e : ∀ j : Fin alarm.pattern.length, completed.pattern.get ⟨j.val,by
      have := j.isLt;change j.val<9 at this;change j.val<15;omega⟩=alarm.pattern.get j :=
    by decide
  exact (h _).trans (e i)

set_option maxRecDepth 6000

theorem detected (t : Trial) (k : Nat) :
    completed.fires (run (Pulse.drive (pending (launch t.bit) t) t.gate) k) ↔
    t=.selected false true ∧ k=63 := by
  by_cases p : k=63
  · subst k
    change completed.fires (output (launch t.bit) t) ↔ _
    rw [fired (output_strip (t:=t) (ready _))]
    unfold test
    cases t <;> decide +revert +kernel
  have h := (response t k).2
  rw [if_neg p] at h
  exact iff_of_false (fun e => (h.mp (needed e)) rfl) (fun e => p e.2)

/-- A change at either of two consecutive physical rows suffices
to remove the detector event on the unit branch. -/
theorem veto :
    let y := run (launch false) 192
    completed.eventually y ∧
    ¬completed.eventually (Switch.flip y 19) ∧
    ¬completed.eventually (Switch.flip (run y 1) 9) := by
  let y := run (launch false) 192
  have p : y=Carry.routed (launch false) false := (ordinary (ready false)).2.2.2.1
  have g (d : Bool) : run (point y d) 1 9=true := by
    rw [p];exact (measure (t:=.selected d true) (ready false)).2.2.2.2.2
  have e (d : Bool) (n : Nat) :
      completed.fires (run (point y d) (1+n)) ↔ d=false ∧ n=63 := by
    have u := detected (.selected d true) n
    change completed.fires (run (Pulse.drive (point (Carry.routed (launch false) false) d)
      true) n) ↔ _ at u
    rw [← p,Carry.drive (g d),← run_add] at u
    simpa only [Trial.selected.injEq,and_true] using u
  have r : Pulse.drive y false=Switch.flip (run y 1) 9 := by
    funext i
    by_cases k : i=9
    · subst i;rw [Switch.flip,if_pos rfl,show run y 1 9=true from g false];rfl
    rw [Switch.flip,if_neg k,Pulse.drive,if_neg k];rfl
  refine ⟨⟨1+63,(e false 63).mpr ⟨rfl,rfl⟩⟩,?_,?_⟩
  · rintro ⟨_|n,h⟩
    · change completed.fires (Switch.flip y 19) at h
      have q := (measure (t:=.selected true true) (ready false)).2.1.report.1
      change signal (Switch.flip (Carry.routed (launch false) false) 19)=1 at q
      rw [p] at h
      rw [signal,if_pos ((marked.iff _).mpr (needed h)),flags,
        show Switch.flip (Carry.routed (launch false) false) 19 9=true from h ⟨9,by decide⟩,
        show Switch.flip (Carry.routed (launch false) false) 19 10=false from h ⟨10,by decide⟩] at q
      contradiction
    rw [show n+1=1+n by omega] at h
    exact Bool.noConfusion ((e true n).mp h).1
  rintro ⟨n,h⟩
  change completed.fires (run (Switch.flip (run y 1) 9) n) at h
  rw [← r,p] at h
  exact Bool.noConfusion (Trial.selected.inj ((detected (.selected false false) n).mp h).1).2

private theorem early_test : ∀ k : Fin 128,
    ¬test (power k.val (patch 192 (power 64 (input false)) true) >>> (191-k.val)) := by
  unfold test
  decide +kernel

theorem bypass :
    ¬completed.eventually (Switch.flip (run (launch false) 65) 9) := by
  let y := Pulse.drive (run (launch false) 64) true
  have f : Switch.flip (run (launch false) 65) 9=y := by
    funext i
    by_cases p : i=9
    · subst i;rw [Switch.flip,if_pos rfl,(ordinary (ready false)).2.1];rfl
    rw [Switch.flip,if_neg p,show 65=64+1 by decide,run_add]
    exact (if_neg p).symm
  rw [f]
  rintro ⟨n,h⟩
  by_cases k : n<128
  · have b := drop (strip_after (driven (m:=192) (strip_after (ready false) 64)
      true) n) (191-n)
    rw [show (1:Int)-↑(192:Nat)+n+↑(191-n:Nat)=0 by omega] at b
    exact early_test ⟨n,k⟩ ((fired b).mp h)
  have g : run y 127=pending (launch false) .bypass := by
    rw [show 127=63+64 by decide,run_add];rfl
  have d := (measure (t:=.bypass) (ready false)).2.2.2.2.2
  rw [show n=127+1+(n-128) by omega,run_add,run_add,g,← Carry.drive d] at h
  exact Trial.noConfusion ((detected .bypass _).mp h).1

/-- The isolated x26 change at tick 128 alters neither current
amount. The next B is -2 and the completion pattern never occurs.
No constraint on the next C is assumed in this comparison. -/
theorem carrier :
    let y := run (launch false) 128
    y 26=true ∧ Carry.amountB reversed=Carry.amountB y ∧ Pair.amount reversed=Pair.amount y ∧
    Carry.amountB (run reversed 64)= -2 ∧ ¬completed.eventually reversed := by
  refine ⟨((strip_after (ready false) 128) 154).trans (by decide +kernel),rfl,rfl,?_,?_⟩
  · have h := drop (strip_after reversed_strip 64) 64
    change Strip (run reversed 64) 0 _ at h
    rw [Carry.amountB,show run reversed 64 9=_ from h 9,
      show run reversed 64 8=_ from h 8,show run reversed 64 27=_ from h 27,
      show run reversed 64 17=_ from h 17,show run reversed 64 75=_ from h 75]
    decide +kernel
  rintro ⟨n,h⟩
  by_cases p : n≤128
  · have f : ∀ i : Fin 129, ¬test (power i.val reversedCode >>> (128-i.val)) := by
      unfold test;decide +kernel
    have g := drop (strip_after reversed_strip n) (128-n)
    rw [show (-128:Int)+n+↑(128-n:Nat)=0 by omega] at g
    exact f ⟨n,by omega⟩ ((fired g).mp h)
  rw [show n=128+(n-128) by omega,run_add,reversed_terminal] at h
  have e : Report (run (seed (power 128 reversedCode)) (n-128)) 0 :=
    seed_quiet (by decide +kernel) (by omega)
  exact (e.2.mp (needed h)) rfl

variable (a : Bool)

theorem event (z : Int) : completed.fires (atTick a z) ↔ a=false ∧ z=256 := by
  by_cases p : z<193
  · refine iff_of_false ?_ (by omega)
    intro h
    have e := (track a z).2.mp (needed h)
    rw [value] at e
    split at e
    · by_cases neg : z<0
      · have b := past a (z/64) (by omega)
        exact e ((State.tag_eq_zero _).mpr ⟨by omega,by omega⟩)
      have u := strip_after (ready a) z.toNat
      have v := drop u (256-z.toNat)
      rw [show (-256:Int)+↑z.toNat+↑(256-z.toNat:Nat)=0 by omega,← forward,
        Int.toNat_of_nonneg (by omega)] at v
      apply (show ¬test (power z.toNat (input a) >>> (256-z.toNat)) from ?_) ((fired v).mp h)
      unfold test
      rcases show z=0 ∨ z=64 ∨ z=128 ∨ z=192 by omega with rfl|rfl|rfl|rfl <;>
        cases a <;> decide +kernel
    exact e rfl
  obtain ⟨n,rfl⟩ : ∃ n : Nat, z=193+n := ⟨(z-193).toNat,by omega⟩
  have q := detected (plain a) n
  have b : pending (launch (plain a).bit) (plain a)=run (launch a) 192 := by
    rw [(ordinary (ready a)).2.2.2.1]
    cases a <;> rfl
  have g : run (run (launch a) 192) 1 9=true := by
    rw [← run_add];exact (ordinary (ready a)).2.2.2.2.1
  rw [b,show (plain a).gate=true by cases a <;> rfl,Carry.drive g,← run_add,
    ← run_add,← forward,show ↑(192+(1+n):Nat)=(193:Int)+n by omega] at q
  rw [q,show 193+(n:Int)=256 ↔ n=63 by omega]
  cases a <;> simp [plain]

theorem times (n t : Nat) :
    completed.fires (run (row a (-32*n)) t) ↔ a=false ∧ t=2048*n+256 := by
  rw [row,after,event]
  exact and_congr_right (fun _ => by omega)

theorem now (i : Int) : completed.fires (row a i) ↔ done (state a i) := by
  rw [row,event,completion]
  exact and_congr_right (fun _ => by omega)

def simulation : Simulation command done completed where
  Rel q x := ∃ a i, q=state a i ∧ x=row a i
  finish := by
    rintro _ _ ⟨a,i,rfl,rfl⟩ h
    exact ⟨0,(now a i).mpr h⟩
  advance := by
    rintro _ _ ⟨a,i,rfl,rfl⟩ h
    refine ⟨64,by decide,⟨a,i+1,(step a i).symm,step_row a i⟩,?_⟩
    intro j hj u
    rw [row,after,event] at u
    apply h
    rw [completion]
    exact ⟨u.1,by omega⟩

theorem halts (i : Int) : Halts command done (state a i) ↔ completed.eventually (row a i) :=
  simulation.correct ⟨a,i,rfl,rfl⟩

end Rule30.Double.Relay.Steer
