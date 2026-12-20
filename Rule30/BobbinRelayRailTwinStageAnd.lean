import Rule30.BobbinRelayRailTwinStageSignalPhysical

/-!
A physical AND gate upstream of both counter stages. The only operand
sites are 0 and -1, with inverted encoding. At tick one, site -1
contains their AND. The other control a occupies a three-bit mask.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.AndGate
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def prefixBits (a p q : Bool) :=
  0xfbb7701c60dc + a.toNat*0x3001000 + (!p).toNat + 2*(!q).toNat

def start (a p q : Bool) (s : Tape) :=
  Rec.concat (prefixBits a p q).testBit 48 (Repeat.unscan [hot] (Repeat.unscan before s))

def test (a p q v : Bool) (s : Tape) :=
  replace (steps (start a p q s) 1) 2 v

def wire (a p q v : Bool) :=
  Repeat.nextBits cold (prefixBits a p q) ^^^ (if v=(p && q) then 0 else 4)

theorem pins (a p q : Bool) (s : Tape) :
    start a p q s 0=(!p) ∧ start a p q s 1=(!q) ∧
    drop (start a p q s) 2=drop (start a true true s) 2 := by
  have same (a p q : Bool) (i : Fin 48) : 2≤i.val →
      (prefixBits a p q).testBit i.val=(prefixBits a true true).testBit i.val := by
    decide +revert +kernel
  refine ⟨?_,?_,?_⟩
  · cases p <;> cases q <;> cases a <;> rfl
  · cases p <;> cases q <;> cases a <;> rfl
  funext i
  rw [drop,drop,start,start,Rec.concat,Rec.concat]
  split
  · exact same a p q ⟨_,by assumption⟩ (Nat.le_add_right 2 _)
  rfl

theorem live (a p q : Bool) (s : Tape) : steps (start a p q s) 1 2=(p && q) := by
  cases a <;> cases p <;> cases q <;> rfl

theorem contact (a p q : Bool) (s : Tape) :
    Rule30.run (row (start a p q s)) 1 (-1)=(p && q) := by
  have h := live a p q s
  rw [←run_eq] at h
  exact h

theorem ordinary (a p q : Bool) (s : Tape) :
    test a p q (p && q) s=steps (start a p q s) 1 := by
  funext i
  rw [test,replace]
  split
  · subst i;exact (live a p q s).symm
  rfl

theorem window (a p q : Bool) (s : Tape) :
    Window (start a p q s) 0 (46+2) (prefixBits a p q).testBit := by
  intro i hi
  rw [Nat.zero_add,start,Rec.concat,if_pos hi]

theorem trace_window (a p q v : Bool) (s : Tape) :
    Window (test a p q v s) 0 (46+2) (wire a p q v).testBit := by
  have same (a p q v : Bool) (i : Fin 48) :
      (if i.val=2 then v else (Repeat.nextBits cold (prefixBits a p q)).testBit i.val)=
      (wire a p q v).testBit i.val := by decide +revert +kernel
  intro i hi
  rw [test,replace]
  have e : steps (start a p q s) 1 (0+i)=(Repeat.nextBits cold (prefixBits a p q)).testBit i :=
    Twin.move (window a p q s) i hi
  rw [e,Nat.zero_add]
  exact same a p q v ⟨i,hi⟩

theorem restored (a p q v : Bool) (s : Tape) :
    drop (test a p q v s) 48=Repeat.unscan before s := by
  have h : trace (steps (start a p q s) 1) 48 1=[hot] := by
    have f := Twin.emit (window a p q s)
    rw [Nat.zero_add] at f
    have b : readEnd 46 (prefixBits a p q)=hot := by cases a <;> cases p <;> cases q <;> rfl
    exact congrArg (fun q => [q]) (f.trans b)
  have d : drop (test a p q v s) 48=drop (steps (start a p q s) 1) 48 := by
    funext i;rw [drop,test,replace,if_neg (by omega)];rfl
  rw [d,Repeat.before,h,start,Rec.tail,Repeat.packed]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.AndGate
