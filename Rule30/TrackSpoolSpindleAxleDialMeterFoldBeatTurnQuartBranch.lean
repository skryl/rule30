import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartEdit

/-!
A raw sign change is permanent across all later holds and writes.
One program-cell change switches 0000 and 1111 with all register
bits preserved. A different site can move a future update without
altering the current hold.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart
set_option maxHeartbeats 2100000
set_option maxRecDepth 6400

def reverse (u : Reg) := {u with dir:=!u.dir}
def select (b : Bool) : Script := if b then 15 else 0
def delay (b : Bool) : Script := if b then 8 else 2
def constant (u : Reg) (b : Bool) := {u with script:=select b}
def defer (u : Reg) (b : Bool) := {u with script:=delay b}

variable {s v u : Reg} {k m : Nat} {b : Bool}

theorem Change.byCode (l : m<51) (a : phase u.script=phase v.script)
    (h : v.seed=u.seed ^^^ 2^m) : Change u v m := by
  refine ⟨l,a,?_⟩
  intro i
  rw [h,Nat.testBit_xor,Nat.testBit_two_pow]
  simp [eq_comm]

theorem reverseSign (u : Reg) : Change u (reverse u) 1 := by
  refine Change.byCode (by decide) rfl ?_
  rcases u with ⟨p,l,d,a⟩
  revert p l d a
  decide +kernel

theorem dispatch (h : u.script=select b) : Change u (constant u (!b)) 4 := by
  rcases u with ⟨p,l,d,a⟩
  change p=select b at h
  subst p
  apply Change.byCode (by decide)
  · cases b <;> rfl
  revert b l d a
  decide +kernel

theorem postpone (h : u.script=delay b) : Change u (defer (reverse u) (!b)) 5 := by
  rcases u with ⟨p,l,d,a⟩
  change p=delay b at h
  subst p
  apply Change.byCode (by decide)
  · cases b <;> rfl
  revert b l d a
  decide +kernel

theorem constantBit (b : Bool) (r : Nat) : (select b).val.testBit (r%4)=b :=
  (by decide +kernel : ∀b : Bool,∀m : Fin 4,(select b).val.testBit m.val=b) b ⟨r%4,by omega⟩

theorem holdOrRun (h : (exec s k).script=select b) (r : Nat) :
    mode (board s) (k+r)=b ∧ command (resume s k 4 r) (site (k+r))=(!b) ∧
    Pulse.read (trial s k 4) (site k)=read (board s) k ∧
    heading (trial s k 4) (site k)=dir (board s) k := by
  have y := dispatch h
  obtain ⟨_,d,a,_⟩ := y.impact 0
  obtain ⟨c,e,_,f,_⟩ := (infinite s).snapshot k
  refine ⟨?_,(y.impact r).1.trans (constantBit (!b) r),a.trans f.symm,d.trans e.symm⟩
  have g := (physical (infinite s (k+r))).2.2.1
  rw [execAdd,active,h] at g
  exact g.trans (constantBit b r)

theorem delayed (h : (exec s k).script=2) :
    mode (board s) k=false ∧ command (trial s k 5) (site k)=false ∧
    write (board s) k=Pulse.written (trial s k 5) (site k) ∧
    mode (board s) (k+1)=true ∧ command (resume s k 5 1) (site (k+1))=false ∧
    mode (board s) (k+3)=false ∧ command (resume s k 5 3) (site (k+3))=true := by
  have y := postpone (b:=false) h
  have c (r : Nat) : mode (board s) (k+r)=(2:Script).val.testBit (r%4) := by
    have e := (physical (infinite s (k+r))).2.2.1
    rw [execAdd,active,h] at e
    exact e
  have r (m : Nat) : command (resume s k 5 m) (site (k+m))=(8:Script).val.testBit (m%4) :=
    (y.impact m).1
  refine ⟨c 0,r 0,?_,c 1,r 1,c 3,r 3⟩
  have g := (infinite s).snapshot k
  refine g.2.2.2.2.trans (Eq.trans ?_ (y.impact 0).2.2.2.symm)
  have e : ∀p : Script,∀l d a : Bool,p=2 →
      let u : Reg := ⟨p,l,d,a⟩
      u.next.value=(defer (reverse u) true).next.value := by decide +kernel
  exact e _ _ _ _ h

theorem signed (h : mode (board s) k=true) :
    let u := trial s k 1
    let j := site k
    Pulse.read u j=read (board s) k ∧ u (j+1)=(!sign (board s) k) ∧
    Pulse.written u j=(write (board s) k+2)%4 := by
  obtain ⟨_,_,a,b⟩ := (reverseSign (exec s k)).impact 0
  obtain ⟨_,_,_,e,f⟩ := (infinite s).snapshot k
  have l := (physical (infinite s k)).2.2.1.symm.trans h
  have g : ∀p : Script,∀u d a : Bool,let v : Reg := ⟨p,u,d,a⟩
      v.active=true → (reverse v).next.value=(v.next.value+2)%4 := by decide +kernel
  refine ⟨a.trans e.symm,?_,b.trans ?_⟩
  · rw [trial,Pulse.alter,HiddenTile.Relay.put,if_pos (by omega)]
    rfl
  rw [f]
  exact g _ _ _ _ l

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart
