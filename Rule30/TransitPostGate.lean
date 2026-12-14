import Rule30.TransitPostMessage

/-!
An arriving bit selects one of two raw addresses to toggle. At the
same time a third address receives an AND-controlled toggle. Every
higher register bit executes its usual two idle updates. This holds
for every delay at least four, with no timing alignment.
-/
namespace Rule30.Transit.Post
open Ruler (frame)
open Arithmetic (Tape Transform Unitriangular Agree)
open West.Wait (Message)

def advance := Lag.advance (idle 0)

def action (b : Bool) : Transform := fun w i =>
  if i=0 then w 0 ^^ (!b) else
  if i=1 then w 1 ^^ b else
  if i=2 then w 2 ^^ (w 0 && w 1) else
  advance (advance w) i

theorem action.unit (b : Bool) : Unitriangular (action b) := by
  intro w v i e
  have cancel : ∀ u v a : Bool, ((u ^^ a) ^^ (v ^^ a))=(u ^^ v) := by decide
  by_cases f : i=0
  · subst i;exact cancel _ _ _
  by_cases g : i=1
  · subst i;exact cancel _ _ _
  by_cases j : i=2
  · subst i
    simp only [action,if_neg f,if_neg g,if_pos rfl,e 0 (by omega),e 1 (by omega)]
    exact cancel _ _ _
  rw [action,action,if_neg f,if_neg f,if_neg g,if_neg g,if_neg j,if_neg j]
  exact (Lag.advance.unit _).comp (Lag.advance.unit _) _ _ _ e

theorem idle_next (k t : Nat) : advance (idle t k)=idle (t+1) k := by
  have phase (a u : Nat) : idle u a=idle 0 (a+u) := rfl
  rw [phase,advance,Lag.advance.follows (idle.digital _),phase k (t+1),← Nat.add_assoc]

theorem twin (t : Nat) : frame marker t 12=frame marker t 13 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [West.tick,West.tick,show (12:Int)+1=13 by decide,
      show (12:Int)+2=14 by decide,show (13:Int)+1=14 by decide,high,ih]
    simp [localRule]

variable {x : Row} {n m : Nat} {b : Bool}

theorem gate (h : Message x n b) (le : 4≤n) (k : Nat) :
    bank x (n+2) k=action b (bank x n k) := by
  have l := loaded h k
  have eq : frame (load x k) n 12=frame (load x k) n 13 := by
    rw [waiting h _ _ (by omega) _ (by decide),waiting h _ _ (by omega) _ (by decide),twin]
  obtain ⟨z,v⟩ := l.arrival
  funext i
  by_cases f : i=0
  · subst i
    rw [action,if_pos rfl,bank,bank,base.1,twice,
      show (13:Int)+1=14 by decide,show (13:Int)+2=15 by decide,
      show (13:Int)+3=16 by decide,show (13:Int)+4=17 by decide,z,v]
    cases b with
    | false => rw [command l le rfl];rfl
    | true => simp
  by_cases g : i=1
  · subst i
    rw [action,if_neg (by decide),if_pos rfl,bank,bank,base.2.1,twice,
      show (11:Int)+1=12 by decide,show (11:Int)+2=13 by decide,
      show (11:Int)+3=14 by decide,show (11:Int)+4=15 by decide,eq,z,v]
    simp
  by_cases j : i=2
  · subst i
    rw [action,if_neg (by decide),if_neg (by decide),if_pos rfl,bank,bank,bank,bank,
      base.1,base.2.1,base.2.2,twice,
      show (10:Int)+1=11 by decide,show (10:Int)+2=12 by decide,
      show (10:Int)+3=13 by decide,show (10:Int)+4=14 by decide,eq,z]
    exact (show ∀ u v c : Bool, (c ^^ ((v==u) && (u || false)))=(c ^^ (u && v)) by decide) _ _ _
  have lo := rays.earlier (show 2<i by omega)
  rw [base.2.2] at lo
  rw [action,if_neg f,if_neg g,if_neg j,aligned h,idle_next,idle_next,bank,idle,
    show k+(n+1+1)=k+n+2 by omega,twice,twice]
  rw [waiting h k n (by omega) (ray i) (by omega),
    waiting h k n (by omega) (ray i+1) (by omega),
    waiting h k n (by omega) (ray i+2) (by omega),
    waiting h k n (by omega) (ray i+3) (by omega),
    waiting h k n (by omega) (ray i+4) (by omega)]

/-- The input width and starting values are unrestricted. The same
encoder works for either payload, independently of the trailing row. -/
theorem apply (h : Message x n b) (le : 4≤n) (w : Tape) (m : Nat) :
    let k := input n w m
    Agree m (bank x n k) w ∧ Agree m (bank x (n+2) k) (action b w) := by
  have e := (initial h w m).2
  exact ⟨e,by rw [gate h le];exact (action.unit b).preserve e⟩

/-- With an arrival delay divisible by 2^m, one fixed left patch
stores the same m-bit input, regardless of how late the message is. -/
theorem timed (h : Message x n b) (le : 4≤n) (w : Tape) (dv : 2^m∣n) :
    let k := input 0 w m
    Agree m (bank x n k) w ∧ Agree m (bank x (n+2) k) (action b w) := by
  have e : Agree m (bank x n (input 0 w m)) w := by
    rw [aligned h]
    obtain ⟨q,rfl⟩ := dv
    intro i lt
    exact ((idle.digital 0).stable lt (input 0 w m) q).trans
      (decode.reads (idle.digital 0) w m i lt)
  exact ⟨e,by rw [gate h le];exact (action.unit b).preserve e⟩

end Rule30.Transit.Post
