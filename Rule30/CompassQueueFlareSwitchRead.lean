import Rule30.CompassQueueFlareSwitchRun

/-! The backward displacement also decodes the pending prefix. A
passive reader uses two boundaries and sixteen upper cells without a
supplied clock. The four-cell physical detector uses neither search. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Switch
open Center.Reverse (word)
open Prefix (End)
open Relay (tape after)
open Watched.Control.Motion.Vault (Ray.walk)

private theorem tail {x : Row} {r : Int} (h : ∀ i>r,x i=false) (t : Nat) :
    run x t (r+↑t)=x r ∧ ∀ i>r+↑t,run x t i=false := by
  induction t with
  | zero => simpa [run] using And.intro (rfl : x r=x r) h
  | succ t ih =>
    constructor
    · rw [run,Rule30.step,show r+↑(t+1:Nat)-1=r+↑t by omega,ih.1,ih.2 _ (by omega),
        ih.2 _ (by omega)]
      simp [localRule]
    intro i hi
    rw [run,Rule30.step,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
    rfl

theorem marker (m : Nat) (b : Bool) (u : Nat) :
    End (run (code.row (tape m b)) u) (216+103*↑(depth m)+↑u) := by
  let x := code.row (tape m b)
  let r := stop (depth m)-↑(depth m)
  have f : stop (depth m)=217+104*↑(depth m) := by
    unfold stop top Key.tap Key.address gate
    rw [(long m).1,(long m).2];omega
  have g : ∀ i>r,x i=false := by
    rw [show x=install (depth m) (after m b) from placed m b]
    exact (Back.earlier (blank _ _ _) _).2
  have z : x r=false := by
    rw [←(tail g (depth m)).1,show x=code.row (tape m b) from rfl,placed,endPoint]
    exact blank _ _ _ _ (by unfold r stop;omega)
  have s : ∀ i>r-1,x i=false := by
    intro i hi
    by_cases e : i=r
    · rw [e,z]
    exact g _ (by omega)
  have a : x (r-1)=true := by
    rw [←(tail s (depth m)).1,show x=code.row (tape m b) from rfl,placed,endPoint,
      show r-1+↑(depth m)=top (delay (depth m)) (index (depth m))+↑(11:Nat)
        by unfold r stop;omega,
      retained _ _ _ 11,upperAfter]
    cases b <;> decide +kernel
  rw [show 216+103*↑(depth m)+↑u=r-1+↑u by unfold r;omega]
  exact ⟨(tail s u).1.trans a,(tail s u).2⟩

def reads (x : Row) (m u : Nat) (b : Bool) :=
  ∃ a j r, ∃ k : Nat,Key.Profile x a j ∧ End x r ∧
    3*(r-a)=84+23*(k:Int)-Key.correction j ∧
    u+k=depth m+6 ∧ r=222+104*↑(depth m)-↑k ∧
    (Ray.walk (word x (r-15) 16) (k-6)).testBit 7=b

private theorem unique : ∀ j k : Key.Index,Key.label j=Key.label k → j=k := by decide +kernel

theorem decoded (m : Nat) (b : Bool) {u : Nat} (h : u≤depth m) (p i : Nat) (v : Bool) :
    reads (run (code.row (tape m b)) u) p i v ↔ p=m ∧ i=u ∧ v=b := by
  let x := run (code.row (tape m b)) u
  let r := 216+103*(depth m:Int)+↑u
  let k := depth m+6-u
  have e : Key.Open (run x k) (index (depth m)) false := by
    unfold x k
    rw [←run_add,Nat.add_sub_of_le (by omega)]
    exact arrival ..
  obtain ⟨a,j,left,g⟩ := Key.displacement e
  rw [show Key.correction (Key.index false)=0 by rfl] at g
  have loc : Key.address (index (depth m))=194+104*↑(depth m) := by
    rw [(long m).2];unfold Key.address gate;omega
  have right : End x r := marker m b u
  have width : 3*(r-a)=84+23*↑k-Key.correction j := by unfold r k at *;omega
  have pos : r=222+104*↑(depth m)-↑k := by unfold r k;omega
  have bit : (Ray.walk (word x (r-15) 16) (k-6)).testBit 7=b := by
    rw [←right.top.run _ 7,Ruler.frame]
    unfold x
    rw [←run_add,show u+(k-6)=depth m by unfold k;omega,row,
      show r-15+↑(7:Nat)+↑(k-6:Nat)=top 6 (index (depth m))+↑(3:Nat)
        by unfold r k top Key.tap;omega,
      retained _ _ _ 3,upperAfter]
    cases b <;> decide +kernel
  constructor
  · rintro ⟨c,y,d,l,f,q,z,t,s,w⟩
    have f1 := Rim.unique (Key.boundary f) (Key.boundary left)
    have f2 : y=j := unique y j (by rw [←f.2,←left.2,f1])
    have q1 := End.unique q right
    rw [f1,q1,f2,width] at z
    have eq : l=k := by omega
    rw [q1,eq] at s w
    have a : p=m := by unfold depth Relay.depth at *;omega
    rw [bit] at w
    exact ⟨a,by subst p;unfold k at *;omega,w.symm⟩
  rintro ⟨rfl,rfl,rfl⟩
  exact ⟨a,j,r,k,left,right,width,by unfold k;omega,pos,bit⟩

def Reading (x : Row) (s : CTS.Config program) :=
  ∃ m u b, reads x m u b ∧ s=atStep (tape m b) u

theorem source (m : Nat) (b : Bool) {u : Nat} (h : u≤depth m) (s : CTS.Config program) :
    Reading (run (code.row (tape m b)) u) s ↔ s=atStep (tape m b) u := by
  constructor
  · rintro ⟨p,i,v,e,rfl⟩
    obtain ⟨rfl,rfl,rfl⟩ := (decoded m b h p i v).mp e
    rfl
  rintro rfl
  exact ⟨m,u,b,(decoded m b h ..).mpr ⟨rfl,rfl,rfl⟩,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Switch
