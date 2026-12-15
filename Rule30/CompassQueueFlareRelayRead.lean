import Rule30.CompassQueueFlareLive

/-! At every prefix tick a passive measurement of two boundaries and
the high sixteen cells recovers the source state, including the bits
already appended. The stationary alarm consults none of this data. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Relay
open Back (ahead)
open Prefix (End gap alarm)
open Center.Reverse (word)
open Watched.Control.Motion.Vault (Ray.walk)
open CTS (Config next)

theorem arrived (n m : Nat) (b : Bool) :
    Rim.Edge (board n (after m b)) (site n+6) 53 42 := by
  have h := Rounds.initial n (fuel (after m b))
  constructor
  · intro i hi
    by_cases z : i<site n
    · rw [(ready n _).1 i z]
      congr 1
      omega
    obtain ⟨k,rfl⟩ : ∃ k : Nat,i=site n+↑k := ⟨(i-site n).toNat,by omega⟩
    have a : ∀ i : Fin 6,(fuel (after m b)).testBit i.val=bit (47+↑i.val) := by
      rw [fuel,payload]
      cases b <;> decide +kernel
    have f := a ⟨k,by omega⟩
    dsimp only at f
    rw [board,h k,f]
    congr 1
    omega
  rw [board,show site n+6=site n+↑(6:Nat) by omega,Rounds.packed (h.higher 6),fuel,payload]
  cases b <;> decide +kernel

theorem boundary (m : Nat) (b : Bool) {u : Nat} (l : u≤depth m) :
    Rim.Edge (run (code.row (tape m b)) u) (ahead (depth m)+6-Rim.offset (depth m-u))
      (Rim.phase (depth m-u)) (Rim.label (depth m-u)) := by
  apply Rim.earlier
  rw [←run_add,Nat.add_sub_of_le l,arrivalRow]
  exact arrived ..

theorem entry (m : Nat) (b : Bool) {u : Nat} (l : u≤depth m) :
    Rim.trigger (run (code.row (tape m b)) u) ↔ u=depth m := by
  rw [Rim.exact (boundary m b l)]
  omega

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
    End (run (code.row (tape m b)) u) (ahead (depth m)+42-↑(depth m)+↑u) := by
  let r := ahead (depth m)+43-↑(depth m)
  let x := code.row (tape m b)
  have g : ∀ i>r,x i=false := by
    rw [show x=install (depth m) (after m b) from placed m b]
    exact (Back.earlier (blank _ _ _) _).2
  have z : x r=false := by
    rw [←(tail g (depth m)).1,show x=code.row (tape m b) from rfl,arrivalRow]
    exact blank _ _ _ _ (by unfold r ahead;omega)
  have s : ∀ i>r-1,x i=false := by
    intro i hi
    by_cases e : i=r
    · rw [e,z]
    exact g _ (by omega)
  have a : x (r-1)=true := by
    rw [←(tail s (depth m)).1,show x=code.row (tape m b) from rfl,arrivalRow,
      show r-1+↑(depth m)=site (8*depth m)+18+↑(24:Nat) by unfold r ahead;omega,
      retained _ _ 24,payload]
    cases b <;> decide +kernel
  rw [show ahead (depth m)+42-↑(depth m)+↑u=r-1+↑u by unfold r;omega]
  exact ⟨(tail s u).1.trans a,(tail s u).2⟩

def reads (x : Row) (m i : Nat) (b : Bool) :=
  ∃ l r k, Rim.Boundary x l ∧ End x r ∧ r-l=gap k+9 ∧
    i+k=depth m ∧ r=51+104*↑(depth m)-↑k ∧
    (Ray.walk (word x (r-15) 16) k).testBit 2=b

theorem decoded (m : Nat) (b : Bool) {u : Nat} (h : u≤depth m) (p i : Nat) (v : Bool) :
    reads (run (code.row (tape m b)) u) p i v ↔ p=m ∧ i=u ∧ v=b := by
  let x := run (code.row (tape m b)) u
  let l := ahead (depth m)+6-Rim.offset (depth m-u)
  let r := ahead (depth m)+42-↑(depth m)+↑u
  have left : Rim.Boundary x l := Rim.boundary (boundary m b h)
  have right : End x r := marker m b u
  have width : r-l=gap (depth m-u)+9 := by unfold r l;rw [Prefix.gap];omega
  have loc : r=51+104*↑(depth m)-↑(depth m-u:Nat) := by unfold r ahead site;omega
  have bit : (Ray.walk (word x (r-15) 16) (depth m-u)).testBit 2=b := by
    rw [←right.top.run _ 2,Ruler.frame]
    unfold x
    rw [←run_add,Nat.add_sub_of_le h,arrivalRow,
      show r-15+↑(2:Nat)+↑(depth m-u:Nat)=site (8*depth m)+18+↑(11:Nat)
        by unfold r ahead;omega,
      retained _ _ 11,payload]
    cases b <;> decide +kernel
  constructor
  · rintro ⟨a,c,k,f,q,z,t,s,w⟩
    rw [Rim.unique f left,End.unique q right,width] at z
    have e := Prefix.sameGap (show gap (depth m-u)=gap k by omega)
    rw [End.unique q right,←e] at s w
    have j : p=m := by unfold depth at *;omega
    rw [bit] at w
    exact ⟨j,by omega,w.symm⟩
  rintro ⟨rfl,rfl,rfl⟩
  exact ⟨l,r,depth p-i,left,right,width,Nat.add_sub_of_le h,loc,bit⟩

def Reading (x : Row) (s : Config program) :=
  ∃ m u b, reads x m u b ∧ s=atStep (tape m b) u

theorem source (m : Nat) (b : Bool) {u : Nat} (h : u≤depth m) (s : Config program) :
    Reading (run (code.row (tape m b)) u) s ↔ s=atStep (tape m b) u := by
  constructor
  · rintro ⟨p,i,v,e,rfl⟩
    obtain ⟨rfl,rfl,rfl⟩ := (decoded m b h p i v).mp e
    rfl
  rintro rfl
  exact ⟨m,u,b,(decoded m b h ..).mpr ⟨rfl,rfl,rfl⟩,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Relay
