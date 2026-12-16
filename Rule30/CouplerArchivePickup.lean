import Rule30.CouplerArchiveResult

/-! One fixed site reads the three MARCH Triple bits. A second
column is quantified out when checking that the received word
cannot occur earlier in the travelling western field. -/
namespace Rule30.Coupler.Archive.Pickup
open Center.Reverse (word short)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
set_option Elab.async false

variable {x : Row} {i j : Int} {m n k r s t u v w : Nat} {a b c : Bool}

def pulse (a b c : Bool) : Nat :=
  match a,b,c with
  | false,false,false => 0x1c6b3ad53e91c0619d6aea
  | true,false,false => 0x2a68f75f4dd1c0619d6aea
  | false,true,false => 0x34a750d53e91c0619d6aea
  | true,true,false => 0x5f82275f4dd1c0619d6aea
  | false,false,true => 0x67750d53e91c0619d6aea
  | true,false,true => 0x1f82275f4dd1c0619d6aea
  | false,true,true => 0x6c7750d53e91c0619d6aea
  | true,true,true => 0x25cf275f4dd1c0619d6aea

def Trace (x : Row) (i : Int) (v : Nat) :=
  ∀t<87,run x t i=v.testBit t

def Western (x : Row) (i : Int) :=
  ∀t<48,run x (t+26) (i-13)=run x t i ∧ run x (t+26) (i-12)=run x t (i+1)

def rollback : Nat → Nat → Nat → Nat
  | 0,v,_ => v
  | n+1,v,u => rollback n ((v >>> 1) ^^^ (v ||| u)) v

def Pair (x : Row) (i : Int) (t n v u : Nat) :=
    (∀r<n,run x (t+r) i=v.testBit r) ∧
    (∀r,r+1<n → (run x (t+r) i || run x (t+r) (i+1))=(v.testBit r || u.testBit r))

theorem retreat (e : Pair x i t n v u) (m : Nat) :
    ∀r,r+m<n → run x (t+r) (i-m)=(rollback m v u).testBit r := by
  induction m generalizing i n v u with
  | zero => simpa [rollback] using e.1
  | succ m ih =>
    let y := (v >>> 1) ^^^ (v ||| u)
    have f (r : Nat) (h : r<n-1) : run x (t+r) (i-1)=y.testBit r := by
      unfold y
      rw [Nat.testBit_xor,Nat.testBit_shiftRight,Nat.testBit_or,Nat.add_comm 1,
        ←e.1 _ (by omega),←e.2 _ (by omega),←Nat.add_assoc,run,step,localRule]
      cases run x (t+r) (i-1) <;> cases run x (t+r) i <;>
        cases run x (t+r) (i+1) <;> decide
    have g : Pair x (i-1) t (n-1) y v := by
      refine ⟨f,fun r h=>?_⟩
      rw [f r (by omega),show i-1+1=i by omega,e.1 _ (by omega)]
    intro r h
    rw [rollback,show i-↑(m+1:Nat)=i-1-↑m by omega]
    exact ih g _ (by omega)

def Tail (x : Row) (i : Int) (t v u : Nat) :=
    ∀r,t+r+1<87 → (run x (t+r) i || run x (t+r) (i+1))=
      (v.testBit (t+r) || u.testBit r)

theorem recent (e : Trace x i v) (f : Tail x i t v u) (h : t<87) :
    Pair x i t (87-t) (v >>> t) u := by
  constructor
  · intro r a
    rw [Nat.testBit_shiftRight,e _ (by omega)]
  intro r a
  rw [Nat.testBit_shiftRight,f _ (by omega)]

theorem extend (e : Trace x i v) (f : Tail x i (t+1) v u) (h : t<87) :
    Tail x i t v (2*u) ∨
      (v.testBit t=false ∧ Tail x i t v (2*u+1)) := by
  have lift {w : Nat} (g : ∀r,w.testBit (r+1)=u.testBit r)
      (l : (v.testBit t || w.testBit 0)=(v.testBit t || run x t (i+1))) :
      Tail x i t v w := by
    intro r d
    cases r with
    | zero => rw [Nat.add_zero,e _ h,l]
    | succ r =>
      rw [g,show t+(r+1)=t+1+r by omega,f r (by omega)]
  have z : ∀r,(2*u).testBit (r+1)=u.testBit r := by
    intro r
    rw [Nat.testBit_add_one,show (2*u)/2=u by omega]
  by_cases a : v.testBit t=false ∧ run x t (i+1)=true
  · right
    exact ⟨a.1,lift (fun r=>by rw [Nat.testBit_add_one,show (2*u+1)/2=u by omega]) (by simp [a.2])⟩
  left
  apply lift z
  cases b : v.testBit t <;> cases c : run x t (i+1) <;> simp_all

end Rule30.Coupler.Archive.Pickup
