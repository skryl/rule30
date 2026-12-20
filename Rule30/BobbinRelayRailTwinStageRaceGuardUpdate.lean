import Rule30.BobbinRelayRailTwinStageRaceGuardXorRun

/-!
A read, a state write and an arithmetic instruction. The next word is
the same in both cases. Its gain depends on the newly written marker.
Two such blocks have constant duration and implement +1, 0 and −1.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


def spend (debit : Bool) := 33+debit.toNat
def tail (debit : Bool) (s : Tape) := pad minusBits 713 (spend debit) s
def order (b debit : Bool) (s : Tape) := load b (tail debit s)
def time (debit : Bool) := 135+15*spend debit

variable {x s : Tape} {n i : Nat} {a b u : Bool}

theorem arithmetic (hn : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead b))
    (d : drop x n=tail u s) (l : u.toNat≤i+b.toNat) :
    Primed (steps x (15*spend u)) (n+713) pulse
      (15*(i+b.toNat-u.toNat)) (Turn.lead b) ∧
    drop (steps x (15*spend u)) (n+713)=s := by
  apply continueAt (w:=minusBits) (by unfold spend;omega) d
  have z : i+b.toNat-u.toNat+spend u=i+gain false b := by
    have t (c : Bool) : gain false c=33+c.toNat := by cases c <;> rfl
    rw [t,spend];omega
  rw [z]
  exact (one (p:=false) (s:=Repeat.unscan (train pulse [] (spend u)) s) hn h d).1

theorem update (hn : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=order b u s) (l : u.toNat≤i+b.toNat) :
    Primed (steps x (time u)) (n+908) pulse
      (15*(i+b.toNat-u.toNat)) (Turn.lead b) ∧ drop (steps x (time u)) (n+908)=s := by
  obtain ⟨v,t⟩ := execute hn h (s:=tail u s) d
  rw [time,steps_add]
  exact arithmetic (by omega) v t l

theorem overwritten (hn : 2≤n) (p : 0<i) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=order true u s) (v : Bool) :
    let j := (if v then i else 0)+1-u.toNat
    Primed (steps (test x n v) (time u-3)) (n+908) pulse (15*j) (Turn.lead true) ∧
    drop (steps (test x n v) (time u-3)) (n+908)=s := by
  obtain ⟨z,e⟩ := trial hn p h d v
  have l : u.toNat≤(if v then i else 0)+true.toNat := by cases u <;> simp [Bool.toNat]
  have q := arithmetic (by omega) z e l
  rw [←steps_add,show 132+15*spend u=time u-3 by unfold time;omega] at q
  exact q

def pairLoad (b c : Bool) (s : Tape) := order b false (order c true s)
def valid (i : Nat) (b c : Bool) : Prop := 1≤i+b.toNat+c.toNat
def updated (i : Nat) (b c : Bool) := i+b.toNat+c.toNat-1

theorem write (hn : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=pairLoad b u s) (l : valid i b u) :
    Primed (steps x 1275) (n+1816) pulse (15*updated i b u) (Turn.lead u) ∧
    drop (steps x 1275) (n+1816)=s := by
  obtain ⟨v,e⟩ := update hn h (s:=order u true s) (u:=false) d (Nat.zero_le _)
  have q := update (by omega) v e l
  rw [←steps_add] at q
  exact q

theorem effect (i : Nat) :
    updated i false false=i-1 ∧ updated i false true=i ∧
    updated i true false=i ∧ updated i true true=i+1 := by
  simp [updated,Bool.toNat]

theorem signals (hn : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead a))
    (d : drop x n=pairLoad b u s) :
    steps x 1 n=(i==0) ∧ steps x 3 (n+3)=result (i==0) b ∧
    steps x 631 (n+908)=(i+b.toNat==0) ∧
    steps x 633 (n+911)=result (i+b.toNat==0) u := by
  have r := actual hn h (b:=b) (s:=tail false (order u true s)) d
  obtain ⟨v,e⟩ := update hn h (s:=order u true s) (u:=false) d (Nat.zero_le _)
  have q := actual (by omega) v (b:=u) (s:=tail true s) e
  rw [←steps_add,←steps_add,←steps_add] at q
  exact ⟨r.1,r.2.2.2.2,q.1,q.2.2.2.2⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
