import Rule30.ForwardLoomBobbinReleaseCard

/-! The timers control only the deadline. At every intermediate sweep
both register locations are occupied by X or Y, independently of the
gate. Timer widths and all command dates are independent of both bits. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Release
open HiddenTile.Ivy.Fifo (Word line)
open Circuit (Runs)
open Circuit.Cubic (timer timed pulse limit small)
set_option Elab.async false

def change : Nat → Bool → Bool
  | 0,b => b
  | k+1,b => !(change k b)

theorem parity (k : Nat) (b : Bool) : change k b=if k%2=0 then b else !b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [change,ih]
    split <;> split <;> first | omega | simp

theorem resume (k n : Nat) (b : Bool) (h : k≤n) :
    change n (change k b)=change (n-k) b := by
  simp only [parity]
  split <;> split <;> split <;> first | omega | simp

def wing (n i : Nat) : Nat → Word
  | 0 => raw ((timer n).fill i)
  | m+1 => children (scan 0 (wing n i m)).ones

theorem schedule (n i m : Nat) (h : m≤n) :
    let s := scan 0 (wing n i m)
    s.write=0 ∧ Runs (n-m) s.ones (pulse i) := by
  induction m with
  | zero =>
    dsimp only [wing,Nat.sub_zero]
    rw [scanned]
    exact ⟨rfl,timed n i⟩
  | succ m ih =>
    obtain ⟨_,r⟩ := ih (by omega)
    rw [show n-m=n-(m+1)+1 by omega,Runs] at r
    exact r

/-- Put an arbitrary changing middle between the same two timers. -/
def frame (n m : Nat) (u : Tape) := wing n 1 m ++ raw u ++ wing n 4 m

def cost (n k m : Nat) := (wing n 1 m).length+k+(wing n 4 m).length
def date (n k : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => date n k m+cost n k m

def Fits (n k : Nat) (f : Nat → Tape) :=
  ∀m,m<n → (raw (f m)).length=k ∧ children (f m)=raw (f (m+1))

theorem layout (n m : Nat) (u : Tape) (h : m≤n) :
    scan 0 (frame n m u)=
    ⟨0,(scan 0 (wing n 1 m)).ones ++ u ++ (scan 0 (wing n 4 m)).ones⟩ := by
  rw [frame,scan.append,scan.append,(schedule n 1 m h).1,scanned,pre,pre]
  exact congrArg (fun q => State.mk q _) (schedule n 4 m h).1

theorem continuation (n m : Nat) (u v : Tape) (h : m<n) (r : children u=raw v) :
    children (scan 0 (frame n m u)).ones=frame n (m+1) v := by
  rw [layout n m u (by omega)]
  simp only [frame,wing,children,List.flatMap_append]
  rw [←children,←children,←children,r]

theorem delivery {n k : Nat} {f : Nat → Tape} (a : Fits n k f) (m : Nat) (h : m≤n) :
    let w := frame n 0 (f 0)
    stamp w m=date n k m ∧ phase (date n k m)=0 ∧ line source w (date n k m)=frame n m (f m) := by
  induction m with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ m ih =>
    obtain ⟨d,p,q⟩ := ih (by omega)
    obtain ⟨l,r⟩ := a m h
    have c : (frame n m (f m)).length=cost n k m := by
      rw [frame,List.length_append,List.length_append,l,cost]
    have s := scan.write (date n k m) (frame n m (f m))
    rw [p,layout n m _ (by omega),c] at s
    have t := produced (frame n 0 (f 0)) (date n k m)
    rw [read,q,p,c,continuation n m _ _ h r] at t
    exact ⟨by rw [stamp,d,q,c,date],s.symm,t⟩

theorem ready {n k : Nat} {f : Nat → Tape} (a : Fits n k f) :
    turns (scan 0 (frame n 0 (f 0))) n=⟨0,[3]++f n++[3,3,3,3]⟩ := by
  obtain ⟨d,p,t⟩ := delivery a n (Nat.le_refl _)
  have u := (schedule n 1 n (Nat.le_refl _)).2
  have v := (schedule n 4 n (Nat.le_refl _)).2
  rw [Nat.sub_self,Circuit.Runs] at u v
  rw [←exact,d,read,t,p,layout n n _ (Nat.le_refl _),u,v]
  rfl

theorem sizeBound (n : Nat) (u : Tape) :
    (frame n 0 u).length≤10*limit n+25+(raw u).length := by
  rw [frame,List.length_append,List.length_append,wing,wing,size ((timer n).fill 1),
    size ((timer n).fill 4),Circuit.Cubic.length,Circuit.Cubic.length]
  have := small n
  omega

def page (n m : Nat) (g : Gate) (a b : Bool) :=
  frame n m (card g (change (n-m) false) a b)

def seed (n : Nat) (g : Gate) (a b : Bool) := page n 0 g a b
def time (n : Nat) := date n 45

theorem bound (n : Nat) (g : Gate) (a b : Bool) :
    (seed n g a b).length≤10*limit n+70 := by
  have t := sizeBound n (card g (change (n-0) false) a b)
  rw [width,Nat.add_assoc] at t
  exact t

theorem renew (n : Nat) (g : Gate) (a b : Bool) :
    Fits n 45 fun m => card g (change (n-m) false) (change m a) (change m b) := by
  intro m h
  refine ⟨width ..,?_⟩
  rw [refresh,show n-m=n-(m+1)+1 by omega,change,Bool.not_not]
  rfl

theorem generated (n m : Nat) (g : Gate) (a b : Bool) (h : m≤n) :
    phase (time n m)=0 ∧
    line source (seed n g a b) (time n m)=page n m g (change m a) (change m b) :=
  (delivery (renew n g a b) m h).2

end Rule30.ForwardLoom.Bobbin.Fifo.Release
