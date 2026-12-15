import Rule30.QuickStopTripletTime

/-! Fifteen input tapes, including a live branch with forever-changing contents. -/
namespace Rule30.Quick.Stop.Free.Port.Triplet

def triple : Bool → Bool → Bool → Nat
  | a,false,c => (if a then 0x424281ce else 0x7580b164e) ^^^ (if c then 0x40000 else 0)
  | false,true,false => 0x1e4f98a2c18e
  | false,true,true => 0x24bae570e
  | true,true,false => 0x3873fff62c18e
  | true,true,true => 0x100fee570e

def input : Word → Nat
  | [] => 0xf4c11a8e
  | [a] => if a then 0x50130e else 0x10130e
  | [a,false] => if a then 0x24f698e else 0x20f698e
  | [a,true] => if a then 0x246a5a8e else 0x1aaa5a8e
  | a::b::c::_ => triple a b c

def row (w : Word) := seedRow (input w)

set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

theorem pairLive (a : Bool) : Write (run (row [a,true]) 11) := by
  have p : Primed (row [a,true]) := init (by cases a <;> decide)
  have q := p.reset (by
    rw [delay,show operand (row [a,true])=sample (input [a,true]) from
      (east _ 27).read (by decide)]
    cases a <;> decide)
  have u := p.replay (n:=35) (east _ _)
  refine ⟨?_,?_⟩
  · cases a
    · exact q.neutral (i:=⟨8,by decide⟩) u (by decide +kernel)
    · exact q.neutral (i:=⟨6,by decide⟩) u (by decide +kernel)
  rw [u.read (by decide)]
  cases a <;> decide +kernel

theorem live (a : Bool) : Rel (config false [a,true]) (row [a,true]) := by
  have p : Primed (row [a,true]) := init (by cases a <;> decide)
  refine .action (by intro e;cases e) ⟨p.armed,p.wait⟩ ?_ ?_ ?_
  · rw [tape,row,faceSeed]
    cases a <;> decide
  · rw [append,row,faceSeed]
    cases a <;> decide
  have g : CTS.next (config false [a,true])=config true [true] := by cases a <;> rfl
  rw [g]
  exact .write (pairLive a)

theorem triplePath (a b c : Bool) :
    trace 6 (config false [a,b,c]) (triple a b c)=true := by
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem start {w : Word} (u : w.length≤3) :
    Rel (CTS.initial program w) (row w) := by
  match w with
  | [] => exact sound (n:=1) (by decide +kernel)
  | [v] => exact sound (n:=2) (by cases v <;> decide +kernel)
  | [v,false] => exact sound (n:=3) (by cases v <;> decide +kernel)
  | [v,true] => exact live v
  | [a,b,c] => cases b <;> exact sound (n:=6) (by cases a <;> cases c <;> decide +kernel)
  | _::_::_::_::_ => simp at u

theorem literal (a b c : Bool) :
    row [a,b,c] 23=a ∧ row [a,b,c] 22=b ∧ row [a,b,c] 19=c := by
  simp only [row,seedRow,show (23:Int)=1+↑(22:Nat) by decide,show (22:Int)=1+↑(21:Nat) by decide,
    show (19:Int)=1+↑(18:Nat) by decide,Decade.east]
  cases a <;> cases b <;> cases c <;> decide

end Rule30.Quick.Stop.Free.Port.Triplet
