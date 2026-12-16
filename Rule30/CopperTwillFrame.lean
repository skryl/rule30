import Rule30.CopperTwillEdited

/-! A first pass accumulates a global bit. Each subsequent letter updates it and supplies an arbitrary array of output bits. The data never select the widths or the schedule. -/
namespace Rule30.Copper.Twill
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Center.Reverse (word)
set_option Elab.async false

def labels (l : Nat) (f : Nat → Lens) :=
  (List.range l).flatMap (fun j => gate (f j))

theorem labelsAdd (l : Nat) (f : Nat → Lens) :
    labels (l+1) f=labels l f++gate (f l) := by
  simp [labels,List.range_succ]

theorem labelsSize (l : Nat) (f : Nat → Lens) : (labels l f).length=2*l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [labelsAdd,List.length_append,ih,show (gate _).length=2 by rfl];omega

theorem kept (l : Nat) (f : Nat → Lens) (s : State) :
    (labels l f).foldl applyTo s=s := by
  induction l with
  | zero => rfl
  | succ l ih => rw [labelsAdd,List.foldl_append,carries,ih]

theorem embedded (l : Nat) (f : Nat → Lens) {j : Nat} (h : j<l) :
    ∃v,labels l f=labels j f++display (f j)::v := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [labelsAdd]
    by_cases e : j=l
    · subst j;exact ⟨[restore (f l)],rfl⟩
    obtain ⟨v,d⟩ := ih (by omega)
    rw [d,List.append_assoc,List.cons_append]
    exact ⟨_,rfl⟩

def delta (b : Bool) : Command := if b then Op.swap.act else id
theorem moves (b q : Bool) : delta b (pin q)=pin (q ^^ b) := by
  cases b <;> cases q <;> rfl

structure Plan (α : Type) where
  gather : α → Bool
  put : α → Bool
  n : Nat
  bit : α → Nat → Lens

variable {α : Type}
def acc (g : α → Bool) (u : List α) := u.foldl (fun a x => a ^^ g x) false

theorem reverseRecOn {motive : List α → Prop} (w : List α) (nil : motive [])
    (append_singleton : ∀ w x,motive w → motive (w++[x])) : motive w := by
  suffices ∀u : List α,motive u.reverse by simpa using this w.reverse
  intro u
  induction u with
  | nil => exact nil
  | cons b u ih => rw [List.reverse_cons]; exact append_singleton _ b ih

theorem accJoin (g : α → Bool) (u v : List α) :
    acc g (u++v)=(acc g u ^^ acc g v) := by
  induction v using reverseRecOn with
  | nil => simp [acc]
  | append_singleton v x ih =>
    rw [←List.append_assoc]
    unfold acc at *
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,ih,
      List.foldl_append,List.foldl_cons,List.foldl_nil,Bool.xor_assoc]

theorem accOne (g : α → Bool) (x : α) : acc g [x]=g x := by simp [acc]

variable (p : Plan α)

def leadIn (w : List α) : Script := delta true::w.map (fun x => delta (p.gather x))
def lines (x : α) : Script := delta (p.put x)::labels p.n (p.bit x)
def scan (w : List α) := w.flatMap (lines p)
def agenda (w : List α) := leadIn p w++scan p w
def span (n : Nat) := (2*p.n+1)*n
def boundary (n k : Nat) := n+1+span p k
def width (n : Nat) := boundary p n n

theorem size (w : List α) : (leadIn p w).length=w.length+1 := by simp [leadIn]

theorem length (u : List α) : (scan p u).length=span p u.length := by
  induction u with
  | nil => simp [scan,span]
  | cons x u ih =>
    rw [scan,List.flatMap_cons,List.length_append,←scan,ih,lines,List.length_cons,
      labelsSize,List.length_cons,span,span,Nat.mul_succ,Nat.add_comm]

theorem total (w : List α) : (agenda p w).length=width p w.length := by
  rw [agenda,List.length_append,size,length];rfl

theorem preload (w : List α) :
    (leadIn p w).foldl applyTo .first=pin (acc p.gather w) := by
  induction w using reverseRecOn with
  | nil => rfl
  | append_singleton w x ih =>
    rw [show leadIn p (w++[x])=leadIn p w++[delta (p.gather x)] by simp [leadIn],
      List.foldl_append,ih,List.foldl_cons,List.foldl_nil,applyTo,moves,accJoin,accOne]

theorem applyScan (w : List α) (q : Bool) :
    (scan p w).foldl applyTo (pin q)=pin (q ^^ acc p.put w) := by
  induction w using reverseRecOn with
  | nil => simp [scan,acc]
  | append_singleton w x ih =>
    rw [show scan p (w++[x])=scan p w++lines p x by simp [scan],List.foldl_append,ih,
      lines,List.foldl_cons,kept,applyTo,moves,accJoin,accOne,Bool.xor_assoc]

end Rule30.Copper.Twill
