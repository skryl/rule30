import Rule30.QuickStopCadencePlaneGenerated

/-! After each diagnostic edit the older bits survive and a new pair is appended. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Plane

open Triplet (Cfg)

theorem selected (a c : Bool) :
    head (altered a c)=true ∧ append (altered a c)=true ∧
    next (altered a c)=port thirdState (after a c) := by
  have h := clock a c 30
  rw [orbit,if_neg (by decide),show 30-30=0 by decide,run,show idle 30=true by decide] at h
  have v : altered a c 30=true := by
    rw [altered,original,Triplet.flip,if_pos rfl,(inputs _ _ _ _).2.2.1]
    rfl
  rw [head,append,next,h,v,port,after,←run_add]
  exact ⟨rfl,rfl,rfl⟩

theorem appended (a c : Bool) (n : Nat) :
    read (4+n+1) (next (altered a c))=[c,false,false,true] := by
  have r : Rel 4 thirdState (after a c) := rejoin a c
  have d : ¬CTS.halted thirdState := by intro q;cases q
  have p := (r.held d).1
  rw [Cadence.head,pace r.warm,if_neg (by decide)] at p
  have q : head (port thirdState (after a c))=c := by
    rw [head,pace r.warm,if_neg (by decide),p]
    change (true && run (after a c) 3 84)=c
    rw [Bool.true_and,third]
  have stage : Rel (4+n) fourthState (run (after a c) 22) := by
    induction n with
    | zero => exact r.step d
    | succ n ih => exact ih.extend
  rw [(selected a c).2.2,read,if_neg (mt r.empty.mp d),arrive r.warm d,q,r.write d]
  simp only [show Triplet.writing thirdState=false by decide,Bool.false_eq_true,if_false]
  exact congrArg (List.cons c) (Ready.finalInput.decode stage)

theorem preserve (a c : Bool) :
    tape (run (original a c) 30)=[false,c,false] ∧
    tape (altered a c)=[true,c,false] ∧
    tape (next (altered a c))=[c,false,false,true] := by
  refine ⟨?_,?_,appended a c 1⟩
  · refine (readout (j:=1) (a:=a) (b:=false) (c:=c) (d:=false)
      (fun i u => fourth _ _ _ _ _ (by omega))).1.trans ?_
    cases a <;> rfl
  have e : empty (altered a c)=false := by
    have h := clock a c 30
    rw [orbit,if_neg (by decide),show 30-30=0 by decide,run,show idle 30=true by decide] at h
    rw [empty,h]
    have v := clock a c 54
    rw [orbit,if_neg (by decide),show idle 54=false by decide] at v
    exact v
  rw [tape,show 6=4+0+1+1 by decide,read,if_neg (by rw [e];decide),
    (selected a c).1,(selected a c).2.1]
  simp only [if_true]
  rw [appended a c 0]
  rfl

theorem generated (a c : Bool) (k : Nat) :
    let y := orbit a c (atTime (4+k))
    tape y=codeword (decide (k%2=1)) false ∧
    head y=decide (k%2=1) ∧ append y=decide (k%2=1) := by
  let p := decide (k%2=1)
  let x := run (after a c) (22*(2+k))
  have g := (rejoin a c).visit (k:=2+k) (fun i _ h => ongoing ⟨i,h⟩)
  have m : iterateSource CTS.next (stateAt (controls true false) 2) (2+k)=
      cyclicState p false := by
    change stateAt [true,true,true,false] (2+k+2)=_
    rw [show 2+k+2=4+k by omega,recurring (Or.inl rfl)]
    rfl
  rw [m] at g
  have y : orbit a c (atTime (4+k))=port (cyclicState p false) x := by
    rw [orbit,atTime,if_neg (by omega),port,(transition _ _).2.2.1]
    unfold x after p
    rw [←run_add,←run_add,show (4+k)%2=k%2 by omega]
    apply congrArg
    omega
  dsimp only
  rw [y]
  have q : Ready (cyclicState p false) := .cycle p
  refine ⟨q.decode g.extend.extend,(q.raw g).trans (transition _ _).2.1,?_⟩
  rw [g.write q.advance.1]
  change Triplet.writing (cyclicState p false)=p
  cases p <;> rfl

end Rule30.Quick.Stop.Free.Port.Cadence.Plane
