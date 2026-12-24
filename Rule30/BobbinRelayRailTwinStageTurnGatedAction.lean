import Rule30.BobbinRelayRailTwinStageTurnGated
import Rule30.BobbinRelayRailTwinStageRaceMinusHigh
import Rule30.BobbinRelayRailTwinStageRaceMinusLow
import Rule30.BobbinRelayRailTwinStageRacePlusHigh
import Rule30.BobbinRelayRailTwinStageRacePlusLow

/-!
Two live NANDs select gains of opposite speed records. A fixed debit
produces data-dependent addition and subtraction. The next command
receives the full modified pulse train and the new marker.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 8000000

structure Code where
  c : Bool
  d : Bool
  deriving DecidableEq

structure Value where
  i : Nat
  b : Bool
  deriving DecidableEq

namespace Value

def first (a : Value) (q : Code) := !(a.b && q.c)
def last (a : Value) (q : Code) := !(a.first q && q.d)
def credit (a : Value) (q : Code) := a.i+(a.first q).toNat+(!(a.last q)).toNat
def enabled (a : Value) (q : Code) := 0<a.credit q
def next (a : Value) (q : Code) : Value := ⟨a.credit q-1,a.last q⟩

theorem bad (a : Value) (q : Code) :
    ¬a.enabled q ↔ a.i=0 ∧ a.b=true ∧ q.c=true := by
  rcases a with ⟨i,b⟩
  rcases q with ⟨c,d⟩
  cases b <;> cases c <;> cases d <;> simp [enabled,credit,first,last,Bool.toNat]

theorem table (i : Nat) (b : Bool) :
    (Value.mk i b).next ⟨false,false⟩=⟨i,true⟩ ∧
    (Value.mk i b).next ⟨false,true⟩=⟨i+1,false⟩ ∧
    (Value.mk i b).next ⟨true,false⟩=⟨i-b.toNat,true⟩ ∧
    (Value.mk i b).next ⟨true,true⟩=⟨if b then i-1 else i+1,b⟩ := by
  cases b <;> exact ⟨rfl,rfl,rfl,rfl⟩

end Value

def partWord (c p : Bool) (s : Tape) :=
  Rec.concat (bits c).testBit 266 (Rec.concat (if p then Race.plus else Race.minus) 713 s)

def block (q : Code) (s : Tape) := partWord q.c false (partWord q.d true s)

variable {x s : Tape} {n i j : Nat} {a : Value} {q : Code} {b c p : Bool}

private theorem half (hn : 2≤n) (h : Primed x n pulse (15*i) (lead b))
    (d : drop x n=partWord c p s) :
    let z := !(b && c)
    Primed x (n+266) pulse (15*(i+12)) (lead z) ∧
    Primed x (n+979) pulse (15*(i+45+(p != z).toNat)) (lead z) ∧
    drop x (n+979)=s := by
  obtain ⟨w,f⟩ := Stage.unpack d
  obtain ⟨u,t⟩ := Stage.unpack f
  have v := transport hn h w
  refine ⟨v,?_,t⟩
  dsimp only
  cases p <;> cases e : !(b && c) <;> rw [e] at v
  · exact Race.MinusLow.active (by omega) v u
  · exact Race.MinusHigh.active (by omega) v u
  · exact Race.PlusLow.active (by omega) v u
  · exact Race.PlusHigh.active (by omega) v u

/-- Both NANDs and both speed records on one unmodified row. The offset
`j` allows a reference clock already advanced by whole periods. -/
theorem pass (hn : 2≤n) (h : Primed x n pulse (15*(j+a.i)) (lead a.b))
    (d : drop x n=block q s) :
    Primed x (n+266) pulse (15*(j+12+a.i)) (lead (a.first q)) ∧
    Primed x (n+1245) pulse (15*(j+57+a.i+(a.first q).toNat)) (lead (a.last q)) ∧
    Primed x (n+1958) pulse (15*(j+90+a.credit q)) (lead (a.last q)) ∧
    drop x (n+1958)=s := by
  obtain ⟨r,y,v⟩ := half (p:=false) (s:=partWord q.d true s) hn h d
  obtain ⟨z,t,e⟩ := half (by omega) y v
  have lo (k : Bool) : (false != k)=k := by cases k <;> rfl
  have hi (k : Bool) : (true != k)=(!k) := by cases k <;> rfl
  rw [lo] at z
  rw [lo,hi] at t
  refine ⟨?_,?_,?_,e⟩
  · rw [show j+12+a.i=j+a.i+12 by omega]
    exact r
  · rw [show j+57+a.i+(a.first q).toNat=j+a.i+45+(a.first q).toNat+12 by omega]
    exact z
  · rw [show j+90+a.credit q=j+a.i+45+(a.first q).toNat+45+(!(a.last q)).toNat by
        unfold Value.credit;omega]
    exact t

theorem renew (hn : 2≤n) (h : Primed x n pulse (15*(j+a.i)) (lead a.b))
    (d : drop x n=block q s) (v : a.enabled q) :
    Primed x (n+1958) pulse (15*(j+91+(a.next q).i)) (lead (a.next q).b) ∧
    drop x (n+1958)=s := by
  have e := (pass hn h d).2.2
  rw [show j+91+(a.next q).i=j+90+a.credit q by
    unfold Value.enabled at v;change j+91+(a.credit q-1)=_;omega]
  exact e

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated
