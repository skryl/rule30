import Rule30.BobbinRelayRailTwinStageTurnRun

/-!
A two-site AND contact controls the forward marker after four more
ticks. Both the original and each intervention expose exactly the
same arbitrary program at that reference row.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.AndWave
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

def prefixBits (p q : Bool) := 0x11914c + (!p).toNat + 2*(!q).toNat
def start (p q : Bool) (s : Tape) :=
  Rec.concat (prefixBits p q).testBit 22 (Repeat.unscan (pulse.take 5) s)
def test (p q v : Bool) (s : Tape) := replace (steps (start p q s) 1) 2 v
def wire (p q v : Bool) :=
  Repeat.nextBits cold (prefixBits p q) ^^^ (if v=(p && q) then 0 else 4)

theorem pins (p q : Bool) (s : Tape) :
    start p q s 0=(!p) ∧ start p q s 1=(!q) ∧
    drop (start p q s) 2=drop (start true true s) 2 := by
  have same (p q : Bool) (i : Fin 22) : 2≤i.val →
      (prefixBits p q).testBit i.val=(prefixBits true true).testBit i.val := by
    decide +revert +kernel
  refine ⟨?_,?_,?_⟩
  · cases p <;> cases q <;> rfl
  · cases p <;> cases q <;> rfl
  funext i
  rw [drop,drop,start,start,Rec.concat,Rec.concat]
  split
  · exact same p q ⟨_,by assumption⟩ (Nat.le_add_right 2 _)
  rfl

theorem live (p q : Bool) (s : Tape) : steps (start p q s) 1 2=(p && q) := by
  cases p <;> cases q <;> rfl

theorem contact (p q : Bool) (s : Tape) :
    Rule30.run (row (start p q s)) 1 (-1)=(p && q) := by
  have h := live p q s
  rw [←run_eq] at h
  exact h

theorem ordinary (p q : Bool) (s : Tape) :
    test p q (p && q) s=steps (start p q s) 1 := by
  funext i
  rw [test,replace]
  split
  · subst i;exact (live p q s).symm
  rfl

theorem window (p q : Bool) (s : Tape) :
    Window (start p q s) 0 (20+2) (prefixBits p q).testBit := by
  intro i hi
  rw [Nat.zero_add,start,Rec.concat,if_pos hi]

theorem after_one (p q v : Bool) (s : Tape) :
    Window (test p q v s) 0 (20+2) (wire p q v).testBit := by
  have same (p q v : Bool) (i : Fin 22) :
      (if i.val=2 then v else (Repeat.nextBits cold (prefixBits p q)).testBit i.val)=
      (wire p q v).testBit i.val := by decide +revert +kernel
  intro i hi
  rw [test,replace]
  have e : steps (start p q s) 1 (0+i)=(Repeat.nextBits cold (prefixBits p q)).testBit i :=
    Twin.move (window p q s) i hi
  rw [e,Nat.zero_add]
  exact same p q v ⟨i,hi⟩

theorem restored (p q v : Bool) (s : Tape) :
    drop (test p q v s) 22=Repeat.unscan (pulse.take 4) s := by
  have h : trace (steps (start p q s) 1) 22 1=[warm] := by
    have f := Twin.emit (window p q s)
    rw [Nat.zero_add] at f
    have b : readEnd 20 (prefixBits p q)=warm := by cases p <;> cases q <;> rfl
    exact congrArg (fun q => [q]) (f.trans b)
  have d : drop (test p q v s) 22=drop (steps (start p q s) 1) 22 := by
    funext i;rw [drop,test,replace,if_neg (by omega)];rfl
  rw [d,Repeat.before,h,start,Rec.tail]
  exact Repeat.packed [warm] (Repeat.unscan (pulse.take 4) s)

theorem boot (p q v : Bool) (s : Tape) :
    Primed (steps (test p q v s) 4) 22 pulse 0 (Turn.lead v) ∧
    drop (steps (test p q v s) 4) 22=s := by
  have z : Live.fits 20 (wire p q v) ((pulse.take 4).reverse++Turn.lead v)=true := by
    cases p <;> cases q <;> cases v <;> decide +kernel
  obtain ⟨b,t⟩ := Live.split (Live.fits_ok (after_one p q v s) z)
  refine ⟨⟨rfl,b,rfl,t⟩,?_⟩
  change trace (steps (test p q v s) 4) 22 4=pulse.take 4 at b
  rw [Repeat.before,b,restored,Repeat.packed]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.AndWave
