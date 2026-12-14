import Rule30.WatchFifteenBranch

/-!
Use the new count in the following program. The same receiver is
present in both branches. Its output is a NAND operand at site 2.
A separate intervention test changes only the computed AND cell.
-/
namespace Rule30.Watched.Control.Fifteen.Gate

open Store
open Twelve (launchBits)

def port (k x : Nat) (v : Bool) (cs : List Nat) :=
  launchBits (bits (rounds k)++(plan receive++plan cs)) (row k x v)
def answer (k x : Nat) (v : Bool) := output (endWord k x v)
def ready (k : Nat) := 36*(k+4)+30
def full (k x : Nat) (ops : List Instruction) := start (k+4) x (train ops probe)

variable {x k : Nat} {a b v f : Bool}

theorem Data.opening (h : Data x a b) (k : Nat) (cs : List Nat) :
    Gap (start (k+4) x cs) 27 (port k x false cs) := by
  obtain ⟨a,b,_⟩ := h.begin k
  have g := Twelve.execute (bits:=Fifteen.bits 3) a
    (Fifteen.bits (rounds k)++(plan receive++plan cs))
  rw [size,show feed (Fifteen.bits 3) (pack (k+4) x)=pack (k+3) (token x) from b,combine k 3] at g
  rw [start,program,show 4*(k+4)=3+rounds k by unfold rounds;omega,time,List.append_assoc]
  exact g

theorem Data.receive (h : Data x a b) (v : Bool) (l : 3≤k) (cs : List Nat) :
    Held (answer k x v) ((a && b) ^^ v) ∧
    Gap (port k x v cs) (ready k-27) (input cs (answer k x v)) := by
  obtain ⟨p,q⟩ := h.depart v l
  have g := Twelve.execute (bits:=Fifteen.bits (rounds k)) p (plan Fifteen.receive++plan cs)
  obtain ⟨m,n⟩ := (q.read l).load cs
  rw [size] at g
  rw [show ready k-27=9*rounds k+30 by unfold ready rounds;omega]
  exact ⟨m,g.trans n⟩

theorem Data.deliver (h : Data x a b) (l : 3≤k) (cs : List Nat) :
    Held (answer k x false) (a && b) ∧
    Gap (start (k+4) x cs) (ready k) (input cs (answer k x false)) := by
  obtain ⟨a,b⟩ := h.receive false l cs
  rw [Bool.xor_false] at a
  have t := (h.opening k cs).trans b
  rw [Nat.add_sub_of_le (show 27≤ready k by unfold ready;omega)] at t
  exact ⟨a,t⟩

theorem Data.site_value (h : Data x a b) (k : Nat) (cs : List Nat) :
    let s := start (k+4) x cs
    s (site (k+4) 1)=a ∧ s (site (k+4) 2)=b ∧
    Rule30.run s 27 (site (k+3) 7)=(a && b) := by
  have p (r : Rail) (y d i : Nat) : build r (pack d y) (site d i)=y.testBit i := by
    rw [site,Control.right,←Nat.testBit_shiftRight,extract]
  dsimp only
  rw [(h.opening k cs).eq,start,launchBits,port,launchBits,row,head,←combine,p,p,p]
  exact ⟨h.bits.1,h.bits.2,(h.begin k).2.2⟩

theorem Data.use (h : Data x a b) (l : 3≤k) (m : Bool) (cs : List Nat) :
    let s := start (k+4) x (packet (.nand m)++cs)
    let z := Rule30.run s 27
    let r := Rule30.run s (ready k)
    z (site (k+3) 7)=(s (site (k+4) 1) && s (site (k+4) 2)) ∧
    r 2=z (site (k+3) 7) ∧ r (-5)=m ∧
    Rule30.run s (ready k+100) 2=(!(r 2 && r (-5))) ∧
    Gap s (ready k+100) (input cs (update (.nand m) (answer k x false))) := by
  obtain ⟨u,w⟩ := h.deliver l (packet (.nand m)++cs)
  obtain ⟨p,q⟩ := apply_instruction (.nand m) cs u rfl
  obtain ⟨e,f,g⟩ := h.site_value k (packet (.nand m)++cs)
  dsimp only
  rw [e,f,g,(w.trans q).eq,w.eq,data,stored _ u,stored _ p]
  exact ⟨rfl,rfl,rfl,rfl,w.trans q⟩

theorem Data.schedule (h : Data x a b) (l : 3≤k) (ops : List Instruction) :
    match verdict ops (a && b) with
    | none => ¬alarm.eventually (full k x ops)
    | some i => First (full k x ops) (ready k+(100*i+1)) := by
  obtain ⟨u,g⟩ := h.deliver l (train ops probe)
  have p := exact_time ops u
  cases e : verdict ops (a && b) <;> rw [e] at p
  · exact mt g.eventual.mp p
  rename_i i
  exact g.completes (n:=100*i+1) p

theorem Data.decisive (h : Data x a b) (l : 3≤k) :
    let s := start (k+4) x probe
    let z := Rule30.run s 27
    let w := Watched.flip z (site (k+3) 7)
    z (site (k+3) 7)=(a && b) ∧
    Rule30.run w (ready k-27) 2=(!(Rule30.run s (ready k) 2)) ∧
    (alarm.eventually w ↔ ¬alarm.eventually s) := by
  obtain ⟨u,g⟩ := h.deliver l probe
  obtain ⟨p,q⟩ := h.receive true l probe
  rw [Bool.xor_true] at p
  have j : Watched.flip (port k x false probe) (site (k+3) 7)=port k x true probe := by
    rw [port,port,launchBits,launchBits,row,row,head,head,←combine,←combine]
    exact toggle _ _ _ _
  refine ⟨(h.site_value k probe).2.2,?_⟩
  dsimp only
  rw [(h.opening _ _).eq,j,q.eq,g.eq,stored _ u,stored _ p,g.eventual,q.eventual]
  refine ⟨rfl,?_⟩
  cases e : (a && b) <;> rw [e] at u p
  · exact iff_of_true ⟨_,(take p.value).1⟩ (skip u.value)
  exact iff_of_false (skip p.value) (fun n => n ⟨_,(take u.value).1⟩)

end Rule30.Watched.Control.Fifteen.Gate
