import Rule30.DoubleRelayCarryTimeline

/-!
A fixed detector for the later B-zero event with negative C.
It first fires after B has left zero. The earlier joint test at
tick 65 decides whether it fires at all.
-/
namespace Rule30.Double.Relay.Carry
open Rotor.Front.Pair.Compass
open Four.Signed (alarm)

/-- The low fourteen bits of 0x2ca7, in increasing site order. -/
def returned : Detector :=
  ⟨0,[true,true,true,false,false,true,false,true,false,false,true,true,false,true],by decide⟩

theorem returned.iff (x : Row) :
    returned.fires x ↔ alarm.fires x ∧ x 9=false ∧ x 10=true ∧ x 11=true ∧ x 12=false ∧ x 13=true := by
  constructor
  · intro h
    refine ⟨?_,h ⟨9,by decide⟩,h ⟨10,by decide⟩,h ⟨11,by decide⟩,h ⟨12,by decide⟩,h ⟨13,by decide⟩⟩
    intro i
    have e : ∀ k : Fin alarm.pattern.length, returned.pattern.get ⟨k.val, by
        have := k.isLt;change k.val<9 at this;change k.val<14;omega⟩=alarm.pattern.get k :=
      by decide
    exact (h _).trans (e i)
  rintro ⟨h,a,b,c,d,f⟩ i
  have hi : i.val<14 := i.isLt
  by_cases p : i.val<9
  · have e : ∀ k : Fin 9, alarm.pattern.get k=returned.pattern.get ⟨k.val, by
        exact Nat.lt_trans k.isLt (show 9<14 by decide)⟩ := by decide
    exact (h ⟨i.val,p⟩).trans (e ⟨i.val,p⟩)
  rcases show i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 by omega with e|e|e|e|e
  · rw [show i=⟨9,by decide⟩ by apply Fin.ext;exact e];exact a
  · rw [show i=⟨10,by decide⟩ by apply Fin.ext;exact e];exact b
  · rw [show i=⟨11,by decide⟩ by apply Fin.ext;exact e];exact c
  · rw [show i=⟨12,by decide⟩ by apply Fin.ext;exact e];exact d
  rw [show i=⟨13,by decide⟩ by apply Fin.ext;exact e];exact f

theorem returned.signal (x : Row) : returned.fires x ↔ signal x=1 ∧ x 11=true ∧ x 12=false ∧ x 13=true := by
  rw [returned.iff,Double.signal,← marked.iff]
  by_cases h : marked x=true <;> cases a : x 9 <;> cases b : x 10 <;> simp [flags,h,a,b]

private theorem miss {x : Row} (h : Report x 0) : ¬returned.fires x := by
  rw [returned.signal,h.1];simp

set_option maxRecDepth 6000

variable (a : Bool)

private theorem prior :
    row a 0 11=false ∧ row a 1 13=false := by
  have h := ready a
  rw [row,row,Int.mul_zero,start,show (64:Int)*1=↑(64:Nat) by decide,forward]
  rw [show launch a 11=(input a).testBit 267 from h 267,
      show run (launch a) 64 13=(first a).testBit 205 from stage1 h 205]
  cases a <;> decide +kernel

theorem outcome (s : Bool) :
    returned.fires (routed (launch a) s) ↔ a=false ∧ s=false := by
  have h := ready a
  rw [returned.signal,(measure h s true).2.2.2.1.report.1,
    show routed (launch a) s 11=(returnWord a s).testBit 75 from stage3 h s 75,
    show routed (launch a) s 12=(returnWord a s).testBit 76 from stage3 h s 76,
    show routed (launch a) s 13=(returnWord a s).testBit 77 from stage3 h s 77]
  cases a <;> cases s <;> decide +kernel

/-- Exact latency on the ordinary and driven tick-65 row. No
later cells are edited in either case. -/
theorem response (s : Bool) (t : Nat) :
    returned.fires (run (Pulse.drive (run (launch a) 64) s) t) ↔
      a=false ∧ s=false ∧ t=127 := by
  let y := Pulse.drive (run (launch a) 64) s
  let z := routed (launch a) s
  have h := ready a
  have k : run z 1 9=(s || !a) := (route h s).2.2.2.1
  have u : result (launch a) s (!a)=run z 64 := by
    change turn z (s || !a)=_
    rw [← k,Relay.ordinary]
  have g : run y 127=z := by
    rw [show 127=63+64 by decide,run_add];rfl
  by_cases e : t=127
  · subst t
    change returned.fires (run y 127) ↔ _
    rw [g]
    exact (outcome a s).trans (by simp)
  refine iff_of_false ?_ (by omega)
  by_cases p : t<63
  · exact miss (between a s (!a) t p).2.1
  obtain ⟨_,_,b,c,d⟩ := measure h s (!a)
  by_cases l : t=63
  · subst t
    change ¬returned.fires (latched (launch a) s)
    rw [returned.signal,b.report.1]
    exact fun e => (show (Pair.finish a true s).tag≠1 by cases a <;> cases s <;> decide) e.1
  by_cases f : t<127
  · rw [show t=63+(1+(t-64)) by omega,run_add]
    exact miss (between a s (!a) (t-64) (by omega)).2.2.1
  change ¬returned.fires (run y t)
  by_cases j : t<191
  · have q : Report (run (Pulse.drive z (s || !a)) (t-128)) 0 :=
      (between a s (!a) (t-128) (by omega)).2.2.2
    rw [drive k,← run_add] at q
    rw [show t=127+(1+(t-128)) by omega,run_add,g]
    exact miss q
  rw [show t=127+64+(t-191) by omega,run_add,run_add,g,← u]
  by_cases v : t=191
  · rw [v,show 191-191=0 by decide,run,returned.signal,d.report.1]
    exact fun e => (show (fourth a s (!a)).tag≠1 by cases a <;> cases s <;> decide) e.1
  exact miss (silent _ _ _ (by omega))

/-- A single-site change at tick 65 eliminates the later event. -/
theorem decisive :
    returned.eventually (run (launch false) 65) ∧
    ¬returned.eventually (Switch.flip (run (launch false) 65) 9) := by
  have b : run (run (launch false) 64) 1 9=false := by
    rw [← run_add]
    exact (ordinary (ready false)).2.1
  have g : Switch.flip (run (run (launch false) 64) 1) 9=
      Pulse.drive (run (launch false) 64) true := by
    funext j
    by_cases p : j=9
    · subst j
      rw [Switch.flip,if_pos rfl,b]
      rfl
    rw [Switch.flip,if_neg p,Pulse.drive,if_neg p];rfl
  rw [show 65=64+1 by decide,run_add,g,← drive b]
  refine ⟨⟨127,(response false false _).mpr ⟨rfl,rfl,rfl⟩⟩,?_⟩
  rintro ⟨t,h⟩
  exact Bool.noConfusion ((response false true t).mp h).2.1

private theorem b_only (i : Int) :
    (state a i).reg.tag=1 → i=0 ∨ i=1 ∨ i=3 := by
  by_cases p : i<0
  · have e := past a i p
    rw [(State.tag_eq_zero _).mpr ⟨by omega,by omega⟩]
    omega
  by_cases f : 4≤i
  · have e := future a i f
    rw [(State.tag_eq_zero _).mpr ⟨by omega,by omega⟩]
    omega
  by_cases b : i=2
  · subst i
    rw [at_two]
    cases a <;> decide
  omega

theorem event (z : Int) : returned.fires (atTick a z) ↔ a=false ∧ z=192 := by
  by_cases p : z=192
  · subst z
    rw [show (192:Int)=↑(192:Nat) by decide,forward,(ordinary (ready a)).2.2.2.1,outcome]
    simp
  refine iff_of_false ?_ (by omega)
  rw [returned.signal,(track a z).1,value]
  rintro ⟨hit,u⟩
  split at hit
  · rcases b_only a _ hit with e|e|e
    · rw [show z=64*0 by omega] at u
      exact Bool.noConfusion ((prior a).1.symm.trans u.1)
    · rw [show z=64*1 by omega] at u
      exact Bool.noConfusion ((prior a).2.symm.trans u.2.2)
    omega
  contradiction

theorem times (n t : Nat) :
    returned.fires (run (row a (-32*n)) t) ↔ a=false ∧ t=2048*n+192 := by
  rw [row,after,event]
  exact and_congr_right (fun _ => by omega)

theorem now (i : Int) : returned.fires (row a i) ↔ done (state a i) := by
  rw [row,event,return_date]
  exact and_congr_right (fun _ => by omega)

def simulation : Simulation command done returned where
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
    rw [return_date]
    exact ⟨u.1,by omega⟩

theorem halts (i : Int) : Halts command done (state a i) ↔ returned.eventually (row a i) :=
  simulation.correct ⟨a,i,rfl,rfl⟩

end Rule30.Double.Relay.Carry
