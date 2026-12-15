import Rule30.HiddenTilePineCheck

/-! A moving selector reads a prescribed low pair on every step.
The downstream row is independent of the selector. The eastern
strip grows from a single known bit under both input polarities. -/
namespace Rule30.HiddenTile.Pine
open Turn (Prefix Present)
open Restart (under Past)
open Ruler (frame)

def put (j : Int) (d : Bool) (y : Row) : Row := fun i =>
  if i<j-2 then under (fun _ => d.toNat) (j-1) 1 y i
  else (d.toNat).testBit (i-(j-2)).toNat

def lay (j : Int) : Nat → Row → Row
  | 0, y => y
  | n+1, y => lay j n (put (j-↑n) (tone n) y)

def lift (j : Int) (c : Bool) (y : Row) := put j c (lay (j-1) 5491 y)

def Below (x : Row) (j : Int) (y : Row) := ∀i<j,x i=y i
def Band (x : Row) (j : Int) (u : Prefix) := Strip x j u.1 u.2

variable {x y : Row} {s d c : Bool} {j : Int} {u : Prefix} {n : Nat}

theorem Below.pair (h : Below x j (put j d y)) : Strip x (j-2) 2 d.toNat := by
  intro i l
  rw [h _ (by omega),put,if_neg (by omega),show (j-2+↑i-(j-2)).toNat=i by omega]

theorem Below.restore (h : Below x j (put j d y)) : Below (step x) (j-1) y := by
  apply Restart.realized (x:=x) (t:=0) (d:=1) (c:=fun _ => d.toNat)
  · intro i l
    rw [run,h _ (by omega),put,if_pos (by omega)]
  intro t ht
  rw [show t=0 by omega,Ruler.origin,
    show j-1-↑(1:Nat)-↑(0:Nat)=j-2 by omega]
  exact h.pair

theorem Below.emit (h : Below x j (put j d y)) (v : x j=s) :
    step x (j-1)=(s ^^ d) := by
  rw [step,localRule,show j-1-1=j-2+↑(0:Nat) by omega,show j-1+1=j by omega,v,
    h.pair _ (by decide),show j-1=j-2+↑(1:Nat) by omega,h.pair _ (by decide)]
  cases s <;> cases d <;> decide

theorem Below.grow (h : Below x j (put j d y)) (p : Band x j u) :
    Band (step x) (j-1) (rise u d) := by
  have m : Present x (j-2) 0 (u.1+2,4*u.2+d.toNat) := by
    rw [Present,Ruler.origin,Nat.add_comm u.1 2]
    exact Pace.join (j:=j) h.pair p (by cases d <;> decide)
  intro i l
  have z := m.next i l
  rw [frame,show j-2+↑i+↑(0+1:Nat)=j-1+↑i by omega] at z
  exact z

theorem walk (g : Below x j (lay j n y)) (a : Band x j u) :
    Below (run x n) (j-↑n) y ∧ Band (run x n) (j-↑n) (tickN u 0 n) := by
  induction n generalizing y with
  | zero =>
    rw [Int.natCast_zero,Int.sub_zero]
    exact ⟨g,a⟩
  | succ n ih =>
    rw [lay] at g
    obtain ⟨b,p⟩ := ih g
    rw [run,tickN,Nat.zero_add,show j-↑(n+1)=j-↑n-1 by omega]
    exact ⟨b.restore,b.grow p⟩

theorem add (u : Prefix) (t n m : Nat) :
    tickN u t (n+m)=tickN (tickN u t n) (t+n) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [←Nat.add_assoc,tickN,ih,tickN,Nat.add_assoc]

theorem train_eq (s : Bool) (n : Nat) : train s n=tickN (1,s.toNat) 0 (17*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,add,Nat.zero_add,←ih,train]

theorem lifted (g : Below x j (lift j c y)) (a : x j=s) :
    Below (run x 5492) (j-5492) y ∧
      Strip (run x 5492) (j-5492) 2675 (pulse (s ^^ c)) := by
  rw [lift] at g
  have p : Band (step x) (j-1) (1,(s ^^ c).toNat) := by
    intro i l
    rw [show i=0 by exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ l),
      Int.natCast_zero,Int.add_zero,g.emit a]
    cases s <;> cases c <;> decide
  have h := walk g.restore p
  have e : 17*323=5491 := rfl
  have q := train_eq (s ^^ c) 323
  rw [e] at q
  rw [←q,show j-1-↑(5491:Nat)=j-5492 by omega] at h
  rw [show (5492:Nat)=1+5491 by rfl,run_add]
  exact ⟨h.1,Strip.trim h.2 (verified _).1 (verified _).2⟩

end Rule30.HiddenTile.Pine
