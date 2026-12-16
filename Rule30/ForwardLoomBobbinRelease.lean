import Rule30.ForwardLoomBobbinReleaseRead
import Rule30.ForwardLoomBobbinReleaseCheck

/-! Exhaustion computes the selected truth table of the *generated*
bits after an arbitrary number of autonomous complementations.
The opposite outcome has a repeating nonempty binary queue. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Release
open HiddenTile.Ivy.Fifo (Word line tick)
set_option Elab.async false

theorem trigger (n : Nat) (g : Gate) (a b : Bool) :
    turns (scan 0 (seed n g a b)) n=triggered g (change n a) (change n b) := by
  have h := ready (renew n g a b)
  rw [Nat.sub_self] at h
  exact h

theorem exit (n : Nat) (g : Gate) (a b : Bool) :
    (∃t,line source (seed n g a b) t=[]) ↔ verdict g (change n a) (change n b)=true := by
  rw [halt,Depth.drop _ n,trigger,result]

theorem successor (w : Word) (m : Nat) :
    (phase (stamp w (m+1)),line source w (stamp w (m+1)))=
    ((turns (scan 0 w) m).write,children (turns (scan 0 w) m).ones) := by
  rw [stamp,produced,←exact,read,scan.write]

theorem closed (w : Word) (k : Nat) (z : State) (v : Bool)
    (e : (∃t,line source w t=[]) ↔ v=true)
    (h : turns (scan 0 w) k=z) (c : turns z 2=z ∧ (z.ones=[] ↔ v=true)) :
    let i := stamp w (k+1)
    let j := stamp w (k+3)
    (phase i,line source w i)=(phase j,line source w j) ∧ (line source w i=[] ↔ v=true) := by
  dsimp only
  have r := successor w k
  rw [h] at r
  constructor
  · rw [r,successor w (k+2),turns.add _ k 2,h,c.1]
  constructor
  · exact fun u => e.mp ⟨_,u⟩
  intro u
  rw [c.2.mpr u] at r
  exact congrArg Prod.snd r

theorem settled (n : Nat) (g : Gate) (a b : Bool) :
    let w := seed n g a b
    let i := stamp w (n+13)
    let j := stamp w (n+15)
    (phase i,line source w i)=(phase j,line source w j) ∧
      (line source w i=[] ↔ verdict g (change n a) (change n b)=true) := by
  have h := congrArg (fun s => turns s 12) (trigger n g a b)
  dsimp only at h
  rw [←turns.add] at h
  exact closed _ (n+12) _ _ (exit n g a b) h (check g (change n a) (change n b))

/-- The stamps of later sweeps freeze exactly at first exhaustion. -/
theorem noEarly {w : Word} {t : Nat} (e : line source w t=[]) (k : Nat) :
    stamp w k≤t := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [stamp]
    apply Classical.byContradiction
    intro b
    let d := stamp w k
    have l : t-d<(line source w d).length := by unfold d;omega
    have f := Gear.peek (x:=w) (t:=d) rfl (t-d) l
    rw [Gear.field,Nat.add_sub_of_le ih,e] at f
    have a := List.getElem?_eq_none_iff.mp f.symm
    omega

/-- Duration of k generated queues, given only the preceding residue state. -/
def span (s : State) : Nat → Nat
  | 0 => 0
  | k+1 => span s k+(children (turns s k).ones).length

theorem elapsed (w : Word) (n k : Nat) :
    stamp w (n+k+1)=stamp w (n+1)+span (turns (scan 0 w) n) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have q := congrArg Prod.snd (successor w (n+k))
    dsimp only at q
    rw [Nat.add_succ n k,stamp,q,turns.add _ n k,ih,span,Nat.add_assoc]

def deadline (n : Nat) (g : Gate) (a b : Bool) :=
  date n 45 (n+1)+span (triggered g (change n a) (change n b)) 12

theorem exhaust (n : Nat) (g : Gate) (a b : Bool) (t : Nat) :
    line source (seed n g a b) t=[] ↔
      verdict g (change n a) (change n b)=true ∧ deadline n g a b≤t := by
  let w := seed n g a b
  have d : stamp w (n+13)=deadline n g a b := by
    have q := delivery (renew n g a b) n (Nat.le_refl _)
    have h : stamp w (n+1)=date n 45 (n+1) := by
      have y : stamp w n=date n 45 n := q.1
      have x : line source w (date n 45 n)=page n n g (change n a) (change n b) := q.2.2
      rw [stamp,y,x,page,frame,List.length_append,List.length_append,width,date,cost]
    rw [elapsed w n 12,h,trigger,deadline]
  constructor
  · intro e
    exact ⟨(exit n g a b).mp ⟨t,e⟩,d ▸ noEarly e (n+13)⟩
  rintro ⟨e,le⟩
  have z := (settled n g a b).2.mpr e
  have y := blank w (stamp w (n+13)) (t-deadline n g a b) z
  rw [d,Nat.add_sub_of_le le] at y
  exact y

theorem same {x y : Word} {t : Nat} (h : line source x t=line source y t) :
    (∃r,line source x r=[]) ↔ ∃r,line source y r=[] := by
  have a (k : Nat) : line source x (t+k)=line source y (t+k) := by
    induction k with
    | zero => exact h
    | succ k ih => rw [←Nat.add_assoc,tick,tick,ih]
  constructor
  · rintro ⟨k,g⟩
    exact ⟨t+k,by rw [←a k,Nat.add_comm];exact blank x k t g⟩
  rintro ⟨k,g⟩
  exact ⟨t+k,by rw [a k,Nat.add_comm];exact blank y k t g⟩

/-- Vary just the two generated slots at time m. Every alternative
occurs in an unmodified run at the same time. Any run taking that
value, including a restart there, has the indicated fate. -/
theorem branch (n m : Nat) (g : Gate) (a b : Bool) (h : m≤n) :
    (∃x y,line source (seed n g x y) (time n m)=page n m g a b) ∧
    ∀w,line source w (time n m)=page n m g a b →
      ((∃t,line source w t=[]) ↔ verdict g (change (n-m) a) (change (n-m) b)=true) := by
  have r := (generated n m g (change m a) (change m b) h).2
  rw [resume m m _ (Nat.le_refl _),resume m m _ (Nat.le_refl _),Nat.sub_self,
    change,change] at r
  refine ⟨⟨_,_,r⟩,?_⟩
  intro w p
  rw [same (p.trans r.symm),exit,resume m n a h,resume m n b h]

end Rule30.ForwardLoom.Bobbin.Fifo.Release
