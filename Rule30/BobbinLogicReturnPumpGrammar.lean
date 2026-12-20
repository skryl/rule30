import Rule30.BobbinLogicReturnPumpSource
import Rule30.Cascade

/-! A binary grammar in Chomsky normal form on nonempty words.
For a repeated 35-bit prefix, a parse subtree carries its start
and length modulo 35, together with the nonterminal. A repeated
such label on a nested path can give a pump measured in blocks. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pump
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def block : Word := Tail.Trio.unit.flatMap Gate.slot

def piece (a : Nat) : Nat → Word
  | 0 => []
  | n+1 => block[a%35]! :: piece (a+1) n

theorem length (a n : Nat) : (piece a n).length=n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [piece,List.length_cons,ih]

theorem same {a b : Nat} (h : a%35=b%35) (n : Nat) : piece a n=piece b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => rw [piece,piece,h,ih (show (a+1)%35=(b+1)%35 by omega)]

theorem split (a n m : Nat) : piece a (n+m)=piece a n ++ piece (a+n) m := by
  induction n generalizing a with
  | zero => simp [piece]
  | succ n ih =>
    rw [Nat.succ_add,piece,piece,List.cons_append,ih,show a+1+n=a+(n+1) by omega]

theorem blocks (n : Nat) : (Action.rep Tail.Trio.unit n).flatMap Gate.slot=piece 0 (35*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Action.rep,List.flatMap_append,Nat.mul_succ,Nat.add_comm,split,
      same (show (0+35)%35=0%35 by decide),ih]
    rfl

theorem spelling (d n : Nat) : word d n=piece 0 (35*n) ++ (suffix d).flatMap Gate.slot := by
  simp only [word,Tail.Trio.tape,Energy.literal,Tail.Trio.board,List.flatMap_append,blocks]
  rw [show (0:Digit).val=0 by rfl,List.replicate_zero,List.append_nil]

structure Grammar (q : Nat) where
  root : Fin q
  letter : Fin q → Bool → Prop
  pair : Fin q → Fin q → Fin q → Prop

variable {q : Nat}
inductive Parses (g : Grammar q) : Fin q → Word → Prop
  | leaf {i b} (h : g.letter i b) : Parses g i [b]
  | join {i j k x y} (h : g.pair i j k) (l : Parses g j x) (r : Parses g k y) :
      Parses g i (x++y)

theorem nonempty {g : Grammar q} {i : Fin q} {w : Word} (h : Parses g i w) :
    0<w.length := by
  induction h with
  | leaf => simp
  | join _ _ _ ih _ => rw [List.length_append];omega

structure Node (q : Nat) where
  label : Fin q
  start : Nat
  span : Nat
  tail : Word

def colors (q : Nat) := 1225*q
def tag (u : Node q) := 1225*u.label.val+35*(u.start%35)+u.span%35

theorem bound (u : Node q) : tag u<colors q := by
  have := u.label.isLt
  unfold tag colors
  omega

def Covers (g : Grammar q) (u : Node q) (e : Nat) :=
  Parses g u.label (piece u.start (u.span+35*e) ++ u.tail)

def Link (g : Grammar q) (u v : Node q) :=
  ∀e, Covers g v e → Covers g u e

def Pumps (g : Grammar q) (B : Nat) (u : Node q) :=
  ∃d, 0<d ∧ d≤B ∧ ∀k, Covers g u (d*k)

def Tight (g : Grammar q) (B : Nat) (u : Node q) :=
  Covers g u 0 ∧ ¬Pumps g B u

variable {g : Grammar q} {u v w : Node q} {B : Nat}

theorem Link.refl (g : Grammar q) (u : Node q) : Link g u u := fun _ p => p

theorem Link.trans (h : Link g u v) (a : Link g v w) : Link g u w :=
  fun e p => h e (a e p)

theorem Link.lower (h : Link g u v) (a : Tight g B u) (p : Covers g v 0) : Tight g B v :=
  ⟨p,fun b => by
    obtain ⟨d,j,k,r⟩ := b
    exact a.2 ⟨d,j,k,fun i => h _ (r i)⟩⟩

theorem Link.distinct (h : Link g u v) (a : Tight g B u)
    (e : u.tail=v.tail) (l : v.span<u.span) (r : u.span≤v.span+B) :
    tag u≠tag v := by
  intro k
  unfold tag at k
  have j : u.label=v.label := Fin.ext (by omega)
  have y : u.start%35=v.start%35 := by omega
  let d := u.span/35-v.span/35
  have z : u.span=v.span+35*d := by unfold d;omega
  apply a.2
  refine ⟨d,by omega,by omega,?_⟩
  intro i
  induction i with
  | zero => exact a.1
  | succ i ih =>
    apply h
    unfold Covers at *
    rw [←j,←same y,←e,Nat.mul_succ,
      show v.span+35*(d*i+d)=u.span+35*(d*i) by omega]
    exact ih

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pump
