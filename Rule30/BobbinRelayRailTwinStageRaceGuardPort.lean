import Rule30.BobbinRelayRailTwinStageRaceGuardRead

/-!
At tick one the first cell is an actual branch port. On a positive
input, raising it starts a fresh marker at zero. A low port passes the
entire count through. The rest of the instruction is identical.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


def raw (b : Bool) := Repeat.nextBits cold (bits b)
def openTrail := (train pulse [] 9).take 134

theorem table (b : Bool) :
    examine 193 (raw b) [] (pulse.reverse.drop 1)
      (openTrail.reverse ++ Turn.lead b)=true := by
  cases b <;> decide +kernel

variable {x y s : Tape} {n i : Nat} {a b : Bool}

theorem gateWindow (c : y n=true) (d : drop y (n+1)=suffix b s) :
    Window y n 195 (raw b).testBit := by
  intro j hj
  cases j with
  | zero => rw [Nat.add_zero,c];cases b <;> rfl
  | succ j =>
    rw [show n+(j+1)=n+1+j by omega]
    change drop y (n+1) j=_
    rw [d,suffix,drop,raw,←Repeat.next_ok,Nat.add_comm 1 j]
    exact fillLocal (n:=195) (fun u hu => if_pos hu) _ _ hj

theorem gateTail (d : drop y (n+1)=suffix b s) :
    drop y (n+195)=Repeat.unscan openTrail s := by
  have t : train pulse [] 9=openTrail ++ [hot] := by decide +kernel
  have concat (u v : Trace) (s : Tape) :
      Repeat.unscan (u++v) s=Repeat.unscan v (Repeat.unscan u s) := by
    induction u generalizing s with
    | nil => rfl
    | cons a u ih => rw [List.cons_append,Repeat.unscan,ih,Repeat.unscan]
  have e : drop (fill cold (load b s)) 195=fill hot (drop (load b s) 195) := by
    funext j
    cases j with
    | zero => cases b <;> rfl
    | succ j =>
      cases j with
      | zero => cases b <;> rfl
      | succ j => rfl
  rw [show n+195=n+1+194 by omega,Rec.split,d,suffix,←Rec.split,e,load,pad,Rec.tail,t,concat]
  exact Repeat.fillSend hot _

theorem openGate (hn : 2≤n) (f : Future y n (pulse.reverse.drop 1))
    (c : y n=true) (d : drop y (n+1)=suffix b s) :
    Primed (steps y 134) (n+195) pulse 0 (Turn.lead b) ∧
    drop (steps y 134) (n+195)=s := by
  have test : examine 193 (raw b) (trace y n 4) (pulse.reverse.drop 1)
      (openTrail.reverse ++ Turn.lead b)=true := by
    have eq (u : Trace) :
        examine 193 (raw b) u (pulse.reverse.drop 1) (openTrail.reverse ++ Turn.lead b)=
        examine 193 (raw b) [] (pulse.reverse.drop 1) (openTrail.reverse ++ Turn.lead b) := by
      rfl
    rw [eq]
    exact table b
  obtain ⟨u,v⟩ := Live.split (examine_ok hn (gateWindow c d) rfl f test)
  have r : trace (steps y 134) (n+195) 134=openTrail := u
  refine ⟨⟨rfl,?_,rfl,v⟩,?_⟩
  · exact (At.take (a:=pulse.take 4) (b:=openTrail.drop 4) u).1
  rw [Repeat.before,r,gateTail d,Repeat.packed]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
