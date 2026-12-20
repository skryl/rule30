import Rule30.ComplexitySwitch

/-!
Conditional construction of arbitrary finite switching networks.
The unimplemented zero exchange is isolated in Cmd.reflect.
All count decrements are legal. Every occurrence of reflect sees one
of the two allowed labels, even while a pointer is negative.
-/
namespace Rule30.Complexity.Switch
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Actions (Cell)
set_option maxHeartbeats 2200000
set_option maxRecDepth 7500
set_option Elab.async false

def copies (u : Code) : Nat → Code
  | 0 => []
  | n+1 => u++copies u n

theorem repeated (u : Code) (n : Nat) :
    (copies u n).length=u.length*n := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

theorem walk (n : Nat) (x : Int) :
    go (copies retreat n) (cursor x)=some (cursor (x-n)) := by
  induction n generalizing x with
  | zero => simp [copies,go]
  | succ n ih =>
    rw [copies,follows (backward x),ih, show x-1-n=x-↑(n+1:Nat) by omega]

theorem returnTo (n : Nat) (x : Int) :
    go (copies advance n) (cursor x)=some (cursor (x+n)) := by
  induction n generalizing x with
  | zero => simp [copies,go]
  | succ n ih =>
    rw [copies,follows (forward x),ih, show x+1+n=x+↑(n+1:Nat) by omega]

def offer (n : Nat) (b : Bool) : Code :=
  copies retreat (n+1)++(choose b++copies advance (n+1))

def touch (n : Nat) (b : Bool) (x : Nat) :=
  if b then (if x=n then n+1 else if x=n+1 then n else x) else x

theorem length (n : Nat) (b : Bool) : (offer n b).length=76+6*n := by
  have l : (choose b).length=70 := by rfl
  rw [offer,List.length_append,List.length_append,repeated,repeated,l]
  change 3*(n+1)+(70+3*(n+1))=_
  omega

theorem adjacent (n x : Nat) (b : Bool) :
    go (offer n b) (cursor x)=some (cursor (touch n b x)) := by
  rw [offer,follows (walk _ _),follows (select _ _),returnTo]
  congr 2
  cases b
  · simp [touch]
  simp only [touch,swap,if_true]
  by_cases e : x=n
  · rw [if_pos (by omega : (↑x:Int)-↑(n+1:Nat)= -1),if_pos e]
    omega
  rw [if_neg (by omega : (↑x:Int)-↑(n+1:Nat)≠ -1),if_neg e]
  by_cases p : x=n+1
  · rw [if_pos (by omega : (↑x:Int)-↑(n+1:Nat)= -1+1),if_pos p]
    omega
  rw [if_neg (by omega : (↑x:Int)-↑(n+1:Nat)≠ -1+1),if_neg p]
  omega

abbrev Network := List (Nat × Bool)

def path : Network → Nat → Nat
  | [],x => x
  | (i,b)::w,x => path w (touch i b x)

def program (w : Network) := w.flatMap fun e => offer e.1 e.2

theorem route (w : Network) (x : Nat) :
    go (program w) (cursor x)=some (cursor (path w x)) := by
  induction w generalizing x with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨i,b⟩ := p
    change go (offer i b++program w) (cursor x)=_
    rw [follows (adjacent _ _ _)]
    exact ih _

theorem cost (w : Network) (n : Nat) (l : ∀p∈w,p.1<n) :
    (program w).length≤w.length*(76+6*n) := by
  induction w with
  | nil => simp [program]
  | cons p w ih =>
    have b := l p (by simp)
    have r := ih (fun q e=>l q (by simp [e]))
    change (offer p.1 p.2++program w).length≤_
    rw [List.length_append,length,List.length_cons,Nat.succ_mul w.length]
    omega

def install (w : Network) : Code := advance++program w

theorem starts (w : Network) : go (install w) (2,0)=some (0,path w 0) := by
  rw [install,show (2,0)=cursor (-1) by rfl,follows (forward _)]
  exact route w 0

end Rule30.Complexity.Switch
