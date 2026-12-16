import Rule30.ForwardLoomBobbinInputs

/-! Compile a sequence of finite Boolean gates. Each gate can
inspect all previous input and result bits. The output of each
gate becomes the next generation's write position. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Action
open HiddenTile.Ivy.Fifo (Word)

abbrev Gate := Word → Bool

def nand (i j : Nat) : Gate := fun u=> !((u[i]?.getD false) && (u[j]?.getD false))

def answers (u : Word) : List Gate → Word
  | [] => []
  | g::gs => g u :: answers (u++[g u]) gs

theorem answers.length (u : Word) (gs : List Gate) :
    (answers u gs).length=gs.length := by
  induction gs generalizing u with
  | nil => rfl
  | cons g gs ih => rw [answers,List.length_cons,ih,List.length_cons]

def prior (u : Word) := value (u.getLast?.getD false)

def program (n : Nat) (prev : Word → Digit) : List Gate → Tape
  | [] => []
  | g::gs => controlled n (gs.length+1) (fun u=>value (g u)-prev u)++
      program (n+1) prior gs

theorem operate (n : Nat) (prev : Word → Digit) (gs : List Gate)
    (u : Word) (l : u.length=n) :
    ∃p,act (program n prev gs) (digits u++prev u::digits (answers u gs))=
      digits u++digits (answers u gs)++[p] := by
  induction gs generalizing u n prev with
  | nil => exact ⟨prev u,by rw [program,none,answers,show digits []=[] from rfl,List.append_nil]⟩
  | cons g gs ih =>
    have a : ∀x y : Digit,x+(y-x)=y := by decide
    obtain ⟨p,h⟩ := ih (n+1) prior (u++[g u]) (by simp [l])
    have e : digits (answers u (g::gs))=
        value (g u)::digits (answers (u++[g u]) gs) := rfl
    refine ⟨p,?_⟩
    rw [program,append,e,controlled.run _ _ _ _ _ _ l
      (by rw [List.length_cons,digits.length,answers.length]),a]
    simp only [digits.join,prior,List.getLast?_concat,Option.getD_some,
      List.append_assoc,show digits [g u]=[value (g u)] from rfl,
      List.cons_append,List.nil_append] at h ⊢
    exact h

def packet (u : Word) (gs : List Gate) :=
  inputs 0 gs.length u++program u.length (fun _=>0) gs

theorem trace (u : Word) (gs : List Gate) :
    ∃p,act (packet u gs) (0::digits (u++answers u gs))=digits (u++answers u gs)++[p] := by
  rw [packet,append,digits.join,loaded _ _ _ (by rw [digits.length,answers.length])]
  exact operate _ (fun _=>0) gs u rfl

def history (s : State) : Nat → Tape
  | 0 => []
  | n+1 => s.write::history (turn s) n

theorem path (s : State) (xs : Tape) (p : Digit)
    (f : act s.ones (s.write::xs)=xs++[p]) :
    history s (xs.length+1)=s.write::xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [act,List.cons_append,List.cons.injEq] at f
    have e : (turn s).write=x := f.1
    have h := ih (turn s) (by rw [e];exact f.2)
    rw [history,List.length_cons,h,e]

theorem executes (u : Word) (gs : List Gate) :
    history ⟨0,packet u gs⟩ (u.length+gs.length+1)=0::digits (u++answers u gs) := by
  obtain ⟨p,f⟩ := trace u gs
  have h := path ⟨0,packet u gs⟩ _ _ f
  rw [digits.length,List.length_append,answers.length] at h
  exact h

theorem history.get (s : State) (n i : Nat) (l : i<n) :
    (history s n)[i]?=some (turns s i).write := by
  induction i generalizing s n with
  | zero =>
    cases n with
    | zero => contradiction
    | succ n => rfl
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [history,List.getElem?_cons_succ,Nat.add_comm i 1,turns.add]
      exact ih (turn s) n (by omega)

theorem answerAt (u : Word) (gs : List Gate) (i : Nat) (l : i<u.length+gs.length) :
    some (turns ⟨0,packet u gs⟩ (i+1)).write=(digits (u++answers u gs))[i]? := by
  rw [←history.get _ (u.length+gs.length+1) _ (by omega),executes]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Action
