import Rule30.WatchHeadCanalCounterpointSource

/-! Every real data tap up through either mark has its literal
logical bit, including the tails waiting behind the head. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Counterpoint
open Compass.Pulse (Word)
open Watched.Control.Motion.Vault (Ray.walk)

def offset : Nat → Nat
  | 1 => 13
  | 2 => 11
  | 3 => 10
  | 4 => 3
  | 5 => 2
  | _ => 0

variable (n : Nat) (a b : Bool)

theorem upperWord : Fast.Top (board n a b) (site n+3918) (code a b) := by
  have g := (top n a b).higher 3917
  rw [show seed a b >>>3917=code a b by cases a <;> cases b <;> decide +kernel,
    show site n+1+↑(3917:Nat)=site n+3918 by omega] at g
  exact g

def actual (k : Nat) :=
  List.ofFn fun i : Fin (current a b k).tape.length =>
    run (board n a b) (time a b k) ((sender n a b).tap (k+1+i.val)+↑(time a b k))

private def sampled (k : Nat) :=
  List.ofFn fun i : Fin (current a b k).tape.length =>
    (Ray.walk (code a b) (time a b k)).testBit (offset (k+1+i.val))

private theorem literal (h : a≠b) (k : Nat) (l : k≤command a) :
    sampled a b k=(current a b k).tape ∧
    k+(current a b k).tape.length≤(if a then 6 else 3) := by
  have v : ∀a b : Bool,a≠b → ∀i : Fin 6,i.val≤command a →
      sampled a b i.val=(current a b i.val).tape ∧
      i.val+(current a b i.val).tape.length≤(if a then 6 else 3) := by decide +kernel
  exact v a b h ⟨k,by unfold command at l;split at l <;> omega⟩ l

theorem location (h : a≠b) (k : Nat) (l : k≤command a)
    (i : Nat) (m : i<(current a b k).tape.length) :
    (sender n a b).tap (k+1+i)=site n+3918+↑(offset (k+1+i)) := by
  have v := (literal a b h k l).2
  rcases (show k+1+i=1 ∨ k+1+i=2 ∨ k+1+i=3 ∨ 4≤k+1+i by omega) with j|j|j|j
  · rw [j,(pins n a b).1,offset];omega
  · rw [j,(pins n a b).2.1,offset];omega
  · rw [j,third,offset];omega
  have e : a=true := by split at v <;> first | assumption | omega
  have f : b=false := by cases b <;> first | rfl | contradiction
  subst a;subst b
  rw [if_pos rfl] at v
  rcases (show k+1+i=4 ∨ k+1+i=5 ∨ k+1+i=6 by omega) with z|z|z
  · rw [z,(laterSites n).1,offset];omega
  · rw [z,(laterSites n).2.1,offset];omega
  rw [z,(laterSites n).2.2,show offset 6=0 from rfl];omega

theorem tape (h : a≠b) (k : Nat) (l : k≤command a) :
    actual n a b k=(current a b k).tape := by
  apply Eq.trans _ (literal a b h k l).1
  unfold actual sampled
  apply congrArg List.ofFn
  funext i
  rw [location n a b h _ l _ i.isLt]
  exact (upperWord n a b).run _ _

/-- The physical readings at both candidate times coincide on
the late positive and the productive negative. -/
theorem same (b : Bool) :
    run (board n true b) 42 (site n+3970)=true ∧
    run (board n true b) 550 (site n+4468)=true := by
  rw [show site n+3970=site n+3918+↑(10:Nat)+↑(42:Nat) by omega,
    show site n+4468=site n+3918+↑(0:Nat)+↑(550:Nat) by omega]
  have g := (upperWord n true b).run 42 10
  have h := (upperWord n true b).run 550 0
  unfold Ruler.frame at g h
  rw [g,h]
  cases b <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Counterpoint
