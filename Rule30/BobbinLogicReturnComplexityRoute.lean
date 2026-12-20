import Rule30.BobbinLogicReturnComplexity

/-! A fixed address alphabet. Each packet reads one assignment bit.
The common substitution is letterwise, so its iterates have small
straight-line grammars even with arbitrarily many assignment bits. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query
open Action (act)
open Branch (lever)
open Drift (Sends)
set_option Elab.async false

def address (xs : List Bool) := xs.flatMap Memory.pulse
def zero (k : Nat) : Tape := List.replicate k 0
def path (xs : List Bool) (i : Nat) := address xs ++ zero i
def mirror (d : Digit) := Memory.packet false d ++ Memory.packet true d
def layers (f : Digit → Tape) : Nat → Tape → Tape
  | 0, u => u
  | n+1, u => (layers f n u).flatMap f
def inject (n i : Nat) (u : Tape) := layers mirror n (layers lever i u)

theorem address_cons (b : Bool) (xs : List Bool) :
    address (b::xs)=Memory.pulse b++address xs := by simp [address]

theorem address_add (xs ys : List Bool) :
    address (xs++ys)=address xs++address ys := by simp [address]

theorem address_length (xs : List Bool) : (address xs).length=6*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [address_cons,List.length_append,ih,List.length_cons,
      show (Memory.pulse x).length=6 by cases x <;> rfl]
    omega

theorem path_length (xs : List Bool) (i : Nat) :
    (path xs i).length=6*xs.length+i := by simp [path,zero,address_length]

theorem path_next (xs : List Bool) (i : Nat) :
    path xs (i+1)=path xs i++[0] := by
  rw [path,path,List.append_assoc]
  exact congrArg _ (List.replicate_append_replicate (a:=(0:Digit)) (n:=i) (m:=1)).symm

theorem mirror_ok (b : Bool) (u : Tape) :
    Sends (Memory.pulse b) (u.flatMap mirror) (Memory.pulse b) u := by
  have l (d : Digit) : Sends (Memory.pulse b) (mirror d) (Memory.pulse b) [d] := by
    have g := (Memory.letter false b d).join (Memory.letter true b d)
    cases b <;> simpa [mirror] using g
  simpa using Race.encode (u:=fun i=>[i]) l u

theorem lever_ok (u : Tape) : Sends [0] (u.flatMap lever) [0] u := by
  have l (d : Digit) : Sends [0] (lever d) [0] [d] := by
    apply Sends.row
    rw [lever.spec,(show ∀d : Digit, 0+d=d by decide) d]
  simpa using Race.encode (u:=fun i=>[i]) l u

theorem mirror_layers (xs : List Bool) (u : Tape) :
    Sends (address xs) (layers mirror xs.length u) (address xs) u := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [address_cons,List.length_cons,layers]
    exact (mirror_ok _ _).thenRun ih

theorem lever_layers (i : Nat) (u : Tape) :
    Sends (zero i) (layers lever i u) (zero i) u := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    rw [show zero (i+1)=[0]++zero i by exact List.replicate_succ,layers]
    exact (lever_ok _).thenRun ih

theorem inject_ok (xs : List Bool) (i : Nat) (u : Tape) :
    Sends (path xs i) (inject xs.length i u) (path xs i) u :=
  (mirror_layers xs _).thenRun (lever_layers i u)

theorem high (xs : List Bool) (i : Nat) :
    Signal (path xs i) (inject xs.length i [3]) 1 := by
  intro p
  exact ((inject_ok xs i [3]).thenRun (Sends.row (p:=p) (q:=p+1) (v:=[]) rfl)).1

theorem light (xs : List Bool) (i : Nat) (r : Digit) :
    Signal (path xs i++[r]) (inject xs.length i (lever 1)) (lamp r) := by
  intro p
  have g : Sends [p] [r+1] [p+lamp r] (put p (r+1)) := by
    apply Sends.row
    decide +revert
  exact (((inject_ok xs i _).thenRun (Sends.row (lever.spec 1 r))).thenRun g).1

def literal (n i j : Nat) : Tape :=
  if j<n then layers mirror j ((inject (n-1-j) i [3]).flatMap (Memory.packet true)) else []

theorem literal_ok (xs : List Bool) (i j : Nat) :
    Signal (path xs i) (literal xs.length i j) (bit (xs[j]?.getD false)) := by
  induction xs generalizing j with
  | nil =>
    intro p
    rw [show literal [].length i j=[] by simp [literal],Action.none]
    rw [show bit (([] : List Bool)[j]?.getD false)=0 by simp [bit],
        (show ∀p : Digit,p+0=p by decide) p]
  | cons b xs ih =>
    cases j with
    | zero =>
      rw [literal,List.length_cons,if_pos (by omega),layers,Nat.add_sub_cancel,Nat.sub_zero]
      rw [path,address_cons,List.append_assoc (Memory.pulse b) (address xs),←path]
      intro p
      rw [List.append_assoc,Action.extend,(Memory.half true b _).1,(Memory.half true b _).2]
      cases b
      · rw [if_neg (by decide),Action.none]
        change _=Memory.pulse false++(path xs i++[p+0])
        rw [(show ∀p : Digit,p+0=p by decide) p]
      rw [if_pos rfl,high xs i p]
      rfl
    | succ j =>
      have e : literal (b::xs).length i (j+1) = (literal xs.length i j).flatMap mirror := by
        simp only [literal,List.length_cons,Nat.succ_lt_succ_iff]
        split
        · rw [layers,show xs.length+1-1-(j+1)=xs.length-1-j by omega]
        rfl
      intro p
      rw [e,path,address_cons,List.append_assoc (Memory.pulse b) (address xs),←path,List.append_assoc,Action.extend,
          (mirror_ok _ _).1,(mirror_ok _ _).2,ih j p,List.getElem?_cons_succ,List.append_assoc]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query
