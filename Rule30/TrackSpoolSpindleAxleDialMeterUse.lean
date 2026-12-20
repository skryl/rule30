import Rule30.TrackSpoolSpindleAxleDialMeterEdit

/-!
A physical XOR write changes the downstream signed arithmetic, including
the arrival time, the measured digits, the carry and the zero test.
The single-site trial uses the very same initial stock as the live run.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter
open Ruler (frame)
open Bank (Boot Entry)
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

def left (p : ListOf) (e : Order) := blocks p ++ firstOps e.1.1
def right (e : Order) (w : ListOf) := lastOps e.1.1 ++ (delay e.2 ++ plan w)
def flipped (e : Order) : Order := (other e.1,e.2)
def dateAt (T : Nat) (p : ListOf) (b : Bool) := beginAt T+time (blocks p) (key b)
def atSite (T i : Nat) := register T-↑(3296*i:Nat)-1227
def altered (x : Row) (T : Nat) (p : ListOf) (b : Bool) :=
  edit x (dateAt T p b+821) (atSite T p.length)

def Use (x : Row) (T : Nat) (p : ListOf) (e : Order) (w : ListOf) (b : Bool) :=
  let t := dateAt T p b
  let j := atSite T p.length
  let z := frame x (t+821)
  let y := altered x T p b
  let v := p++flipped e::w
  let a := arrive T v b
  x j=e.1.2 ∧ frame x (t+816) j=e.1.2 ∧ z j=update e.1 (value p b) ∧
    y j=(!(z j)) ∧ (∀i,i≠j → y i=z i) ∧
    (t+821<a) ∧ (a:Int)=↑(base T v.length)+12*count v b ∧
    Branch (frame y (a-(t+821))) (address T v.length) (mod4 (count v b)) (value v b)

theorem paths (p : ListOf) (e : Order) (w : ListOf) :
    plan (p++e::w)=path (left p e) (right e w) e.1.2 ∧
    plan (p++flipped e::w)=path (left p e) (right e w) (!e.1.2) := by
  simp only [plan,blocks,List.flatMap_append,List.flatMap_cons,record,command,path,left,right,
    flipped,other,List.append_assoc,List.cons_append]
  simp

theorem factors (T : Nat) (p : ListOf) (e : Order) (w : ListOf) (b : Bool) :
    24≤cells (right e w) ∧
    spot T (left p e)=atSite T p.length ∧
    total T b (left p e)=dateAt T p b+648 ∧
    whenAt T (left p e) b=dateAt T p b+821 ∧
    loadedBit (left p e) b e.1.2=update e.1 (value p b) := by
  have a := score p b
  have s := plus (blocks p) (firstOps e.1.1) (key b)
  have g := Dial.table e.1.1
  have t : total T b (left p e)=dateAt T p b+648 := by
    rw [total,left,s.2.1,a.2.1,(g.2.2 _).1,dateAt]
    omega
  refine ⟨?_,?_,t,?_,?_⟩
  · rw [right,(plus _ _ 0).1,g.2.1];omega
  · rw [spot,site,stop,left,s.1,g.1,a.1,atSite];omega
  · rw [whenAt,t]
  rw [loadedBit,left,s.2.2,a.2.1]
  rfl

variable {x : Row} {T L : Nat} {b : Bool}

theorem use (h : Boot x T L b) (y : Row) (p : ListOf) (e : Order) (w : ListOf) :
    Use (prepared x y T (p++e::w)) T p e w b := by
  let v := p++flipped e::w
  have l : v.length=(p++e::w).length := by unfold v;simp
  obtain ⟨g,a,t,u,s⟩ := factors T p e w b
  obtain ⟨m,r⟩ := paths p e w
  have q := control h (left p e) (right e w) e.1.2 y (phase T v.length)
  dsimp only at q
  rw [←m,a,t,u,s,show dateAt T p b+648+168=dateAt T p b+816 by omega] at q
  obtain ⟨_,out,k⟩ := terminal v T b
  have v' : plan v=path (left p e) (right e w) (!e.1.2) := r
  rw [v'] at out
  have z := trigger h g out y (phase T v.length)
  dsimp only at z
  rw [←m,←v',a,u,←arrive,residue,(terminal (p++e::w) T b).1,←l] at z
  have eq : prepared x y T (p++e::w)=board x y T (plan (p++e::w)) (phase T v.length) :=
    by rw [prepared,l]
  rw [eq]
  exact ⟨q.1,q.2.1,q.2.2,if_pos rfl,fun _ o=>if_neg o,z.1,k,z.2⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter
