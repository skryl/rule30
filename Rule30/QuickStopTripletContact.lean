import Rule30.QuickStopTripletCode

/-! The third symbol reaches the second position, then the head. Separate one-site changes veto the later double write. -/
namespace Rule30.Quick.Stop.Free.Port.Triplet

def flip (x : Row) (i : Int) : Row := fun j => if i=j then !x j else x j

theorem unique (x : Row) (i j : Int) : flip x i j≠x j ↔ j=i := by
  by_cases h : j=i
  · subst j;simp [flip]
  simp [flip,Ne.symm h,h]

theorem one (z k : Nat) : flip (seedRow z) (1+↑k)=seedRow (z ^^^ 2^k) := by
  funext i
  by_cases h : i≤0
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
    rw [flip,if_neg (by omega),seedRow,seedRow,Decade.west,Decade.west]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [flip,seedRow,seedRow,Decade.east,Decade.east,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases e : k=j
  · subst k
    rw [if_pos rfl,decide_eq_true rfl,Bool.xor_true]
  rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false]

theorem late (a b c : Bool) :
    run (row [a,b,c]) 11=seedRow (advance (triple a b c)) := by
  cases b <;> apply replay <;> cases a <;> cases c <;> decide +kernel

theorem rear (a c : Bool) :
    flip (row [a,false,c]) 19=row [a,false,!c] := by
  rw [row,row,show (19:Int)=1+↑(18:Nat) by decide,one]
  apply congrArg seedRow
  cases a <;> cases c <;> decide

theorem middle (c : Bool) :
    Rel (config true [false,!c]) (flip (run (row [false,false,c]) 11) 22) := by
  rw [late,show (22:Int)=1+↑(21:Nat) by decide,one]
  exact sound (n:=3) (by cases c <;> decide +kernel)

def Suppress (x : Row) (u v : Bool) :=
  Ready x ∧ tape x=[u,v] ∧ append x=false ∧ Rel (config false [v]) (run x 11)

theorem suppress {z : Nat} {u v : Bool}
    (h : check z=true ∧ decode (z%2^24)=[u,v] ∧ pins (z%2^24)=false ∧
      trace 2 (config false [v]) (advance z)=true) : Suppress (seedRow z) u v :=
  ⟨ready h.1,by rw [tape,faceSeed,h.2.1],by rw [append,faceSeed,h.2.2.1],
   by rw [replay h.1];exact sound h.2.2.2⟩

theorem head (a : Bool) :
    Suppress (flip (run (row [a,true,false]) 11) 23) false false := by
  rw [late,show (23:Int)=1+↑(22:Nat) by decide,one]
  apply suppress
  cases a <;> decide +kernel

theorem control (a : Bool) :
    Suppress (flip (run (row [a,true,true]) 11) 11) true true ∧
    Suppress (flip (run (row [a,true,true]) 11) 24) true true := by
  rw [late,show (11:Int)=1+↑(10:Nat) by decide,one,show (24:Int)=1+↑(23:Nat) by decide,one]
  constructor <;> apply suppress <;> cases a <;> decide +kernel

end Rule30.Quick.Stop.Free.Port.Triplet
