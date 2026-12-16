import Rule30.TrackLyricSlope
import Rule30.DoubleRelayBobbinTrackFixed

/-! Exact first disagreements on the ordinary moving Queue. The
only possible rays of first disagreement for Weave words are the
two taps at indices 24n+1 and 24n+2. This applies to the fixed
eight-rule compiler regardless of the program and registers. -/
namespace Rule30.TrackQuorum
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Weave (input)
open scoped List
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def seed (p : CTS.Program) (u : Word) := (Queue.code p).row (input u)
def ray (p : CTS.Program) (n d : Nat) := (Queue.panel p).tap (24*n+d)

theorem divided {u v : Word} (e : u.head?≠v.head?) :
    ∃d m n : Nat,1≤d ∧ d≤2 ∧ Queue.body u=2^d*m ∧ Queue.body v=2^d*n ∧ m%2≠n%2 := by
  cases u with
  | nil =>
    cases v with
    | nil => exact False.elim (e rfl)
    | cons b v =>
      cases b
      · exact ⟨2,0,1+2*Queue.body v,by decide,by decide,rfl,by simp only [Queue.body,Bool.toNat_false,Bool.toNat_true];omega,by omega⟩
      · exact ⟨1,0,3+4*Queue.body v,by decide,by decide,rfl,by simp only [Queue.body,Bool.toNat_false,Bool.toNat_true];omega,by omega⟩
  | cons a u =>
    cases v with
    | nil =>
      cases a
      · exact ⟨2,1+2*Queue.body u,0,by decide,by decide,by simp only [Queue.body,Bool.toNat_false,Bool.toNat_true];omega,rfl,by omega⟩
      · exact ⟨1,3+4*Queue.body u,0,by decide,by decide,by simp only [Queue.body,Bool.toNat_false,Bool.toNat_true];omega,rfl,by omega⟩
    | cons b v =>
      refine ⟨1,2+a.toNat+4*Queue.body u,2+b.toNat+4*Queue.body v,by decide,by decide,
        by rw [Queue.body];omega,by rw [Queue.body];omega,?_⟩
      cases a <;> cases b <;> first | exact False.elim (e rfl) | (simp only [Bool.toNat_false,Bool.toNat_true];omega)

theorem age (z : Word) {u : Word} {d m : Nat} (h : Queue.body u=2^d*m) :
    Queue.launch 0 (z++u)=Queue.launch 0 z+2^(3*z.length+d)*m := by
  rw [Queue.formula,Queue.formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul,
    Queue.append,h,Nat.pow_add,Nat.mul_assoc]
  omega

theorem mark (p : CTS.Program) (z : Word) {u v : Word} (e : u.head?≠v.head?) :
    ∃d : Nat,1≤d ∧ d≤2 ∧ Rightmost ((Queue.code p).row (z++u))
      ((Queue.code p).row (z++v)) ((Queue.panel p).tap (3*z.length+d)) := by
  obtain ⟨d,m,n,a,b,c,f,g⟩ := divided e
  let q := Queue.panel p
  let r := 3*z.length+d
  let t := Queue.launch 0 z
  refine ⟨d,a,b,?_⟩
  rw [Queue.encoded,Queue.encoded,Queue.install,Queue.install,
    Queue.Panel.deck,Queue.Panel.deck,age z c,age z f]
  constructor
  · rw [q.stride t r m,q.stride t r n]
    exact (show ∀x a b : Bool,a≠b → (x ^^ a)≠(x ^^ b) by decide) _ _ _
      (by simp;omega)
  intro i hi
  exact (q.periodic t r m i hi).trans (q.periodic t r n i hi).symm

theorem split {u v : Word} (e : u≠v) :
    ∃z a b : Word,u=z++a ∧ v=z++b ∧ a.head?≠b.head? := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact False.elim (e rfl)
    | cons b v => exact ⟨[],[],b::v,rfl,rfl,by simp⟩
  | cons a u ih =>
    cases v with
    | nil => exact ⟨[],a::u,[],rfl,rfl,by simp⟩
    | cons b v =>
      by_cases h : a=b
      · subst b
        obtain ⟨z,x,y,rfl,rfl,t⟩ := ih (v:=v) (fun q => e (by rw [q]))
        exact ⟨a::z,x,y,rfl,rfl,t⟩
      exact ⟨[],a::u,b::v,rfl,rfl,by simpa⟩

theorem head (a : Word) : (input a).head?=a.head?.map Bool.not := by
  cases a with
  | nil => rfl
  | cons b a => cases b <;> rfl

theorem joined (u v : Word) : input (u++v)=input u++input v := by
  rw [input,List.flatMap_append];rfl

theorem onset (p : CTS.Program) (z : Word) {a b : Word} (e : a.head?≠b.head?) :
    ∃d : Nat,1≤d ∧ d≤2 ∧ Rightmost (seed p (z++a)) (seed p (z++b)) (ray p z.length d) := by
  have h : (input a).head?≠(input b).head? := by
    rw [head,head]
    cases u : a.head? <;> cases v : b.head? <;> rw [u,v] at e <;> simp_all
  rw [seed,seed,joined,joined]
  have w := mark p (input z) h
  rw [DoubleRelay.Bobbin.Weave.length,show 3*(8*z.length)=24*z.length by omega] at w
  exact w

theorem distinct (p : CTS.Program) (z : Word) {a b : Word} (e : a≠b) :
    ∃n d : Nat,z.length≤n ∧ 1≤d ∧ d≤2 ∧
      Rightmost (seed p (z++a)) (seed p (z++b)) (ray p n d) := by
  obtain ⟨u,x,y,rfl,rfl,h⟩ := split e
  obtain ⟨d,c,f,g⟩ := onset p (z++u) h
  rw [List.append_assoc,List.append_assoc] at g
  exact ⟨_,d,by rw [List.length_append];omega,c,f,g⟩

theorem bound (p : CTS.Program) (i : Nat) : (Queue.panel p).tap i≤ -3-(i:Int) := by
  induction i with
  | zero =>
    obtain ⟨a,b,_⟩ := (Queue.panel p).geometry 0
    rw [←b]
    change -2-↑((Queue.panel p).distance 0)≤(-3:Int)-↑(0:Nat)
    omega
  | succ i ih =>
    have a := (Queue.panel p).decreasing (Nat.lt_succ_self i)
    rw [Nat.succ_eq_add_one] at a
    omega

theorem firstDifference {x y : Row} {j : Int} (a : Rightmost x y j) (s : Int)
    (h : j≤s) : (∀t : Nat,t<(s-j).toNat → run x t s=run y t s) ∧
      run x (s-j).toNat s≠run y (s-j).toNat s := by
  constructor
  · intro t ht
    have u := (Ruler.front a t).2 (s-t) (by omega)
    rwa [Ruler.frame,Ruler.frame,show s-↑t+↑t=s by omega] at u
  have u := (Ruler.front a (s-j).toNat).1
  rwa [Ruler.frame,Ruler.frame,show j+↑(s-j).toNat=s by omega] at u

end Rule30.TrackQuorum
