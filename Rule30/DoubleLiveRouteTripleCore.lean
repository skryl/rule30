import Rule30.DoubleLiveRouteWrite

/-!
Three independent input trains. A slot has a program bit and two
operand bits. Pulse phases 45, 49 and 51 reset site 1 exactly when
needed to realize arbitrary trains by solving to the left. At phase
55 a single ordinary Rule 30 cell is the AND of all three inputs.
-/
namespace Rule30.Two.Grid.Triple
open Double.Live

structure Lane where
  permit : Bool
  left : Bool
  right : Bool
  deriving DecidableEq

def idle : Lane := ⟨true,false,false⟩
def Lane.out (v : Lane) := v.permit && v.left && v.right
abbrev Tape := Nat → Lane

def pulse (v : Lane) (k : Nat) :=
  if k=0 then v.permit else if k=4 then !v.left else if k=6 then !v.right else true

def level (a : Tape) (t : Nat) :=
  if 45≤t%64 then pulse (a (t/64)) (t%64-45) else true

def Fits (z : Row) (a : Tape) := ∀ i : Nat, z (-↑i)=west (level a) i 0
def shift (a : Tape) (n : Nat) : Tape := fun i => a (n+i)

variable {z : Row} {a : Tape}

theorem phase (a : Tape) (n k : Nat) (l : k≤10) :
    level a (64*n+45+k)=pulse (a n) k := by
  rw [level,if_pos (by omega),show (64*n+45+k)/64=n by omega,
    show (64*n+45+k)%64-45=k by omega]

private def model (v : Lane) (last : Bool) : Nat → Nat → Bool
  | k, 0 => pulse v k
  | 0, i+1 => if i=10 then last else decide ((i+1)%2=0)
  | k+1, i+1 => localRule (model v last k i) (model v last k (i+1)) (model v last k (i+2))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem check : ∀ p x y last : Bool,
    let f := model ⟨p,x,y⟩ last
    f 0 1=false ∧ f 4 1=false ∧ f 6 1=false ∧
    f 1 1=(!p) ∧ f 5 1=(!p ^^ x) ∧ f 7 1=(!p ^^ x ^^ y) ∧ f 10 1=(p && x && y) := by
  decide +kernel

private theorem modeled (z : Row) (a : Tape) (n k i : Nat)
    (small : k≤10) (bound : k+i≤11)
    (past : ∀ t≤64*n+45+k, run z t 0=level a t) :
    run z (64*n+45+k) i=model (a n) (run z (64*n+45) 11) k i := by
  induction k generalizing i with
  | zero =>
    cases i with
    | zero => exact (past _ (by omega)).trans (phase a n 0 (by decide))
    | succ i =>
      by_cases e : i=10
      · subst i;rfl
      have high (t : Nat) (h : t<45) : run (run z (64*n)) t 0=true := by
        rw [← run_add,past _ (by omega),level,if_neg (by omega)]
      have f := Double.Pulse.five_pairs high (i/2) 45 (by omega) (by decide)
      rw [← run_add] at f
      rw [model,if_neg e]
      by_cases u : (i+1)%2=0
      · rw [decide_eq_true u,show (↑(i+1:Nat):Int)=2*↑(i/2:Nat)+2 by omega]
        exact f.2
      rw [decide_eq_false u,show (↑(i+1:Nat):Int)=2*↑(i/2:Nat)+1 by omega]
      exact f.1
  | succ k ih =>
    cases i with
    | zero => exact (past _ (by omega)).trans (phase a n _ small)
    | succ i =>
      have u (j : Nat) (l : k+j≤11) := ih j (by omega) l (fun t h => past _ (by omega))
      rw [Nat.add_succ,run,Rule30.step,show (↑(i+1:Nat):Int)-1=↑i by omega,
        show (↑(i+1:Nat):Int)+1=↑(i+2:Nat) by omega,
        u _ (by omega),u _ (by omega),u _ (by omega),model]

private theorem boundary (z : Row) (a : Tape) (t : Nat)
    (past : ∀ j≤t, run z j 0=level a j) :
    (run z t 0 || run z t 1)=level a t := by
  rw [past t (Nat.le_refl t)]
  by_cases l : t%64=45 ∨ t%64=49 ∨ t%64=51
  · let n := t/64
    let k := t%64-45
    have e : 64*n+45+k=t := by unfold k n;omega
    have f := modeled z a n k 1 (by unfold k;omega) (by unfold k;omega)
      (fun j g => past _ (by omega))
    rw [e] at f
    have g := check (a n).permit (a n).left (a n).right (run z (64*n+45) 11)
    have r : run z t 1=false := by
      apply f.trans
      rcases show k=0 ∨ k=4 ∨ k=6 by unfold k;omega with u|u|u
      · rw [u];exact g.1
      · rw [u];exact g.2.1
      rw [u];exact g.2.2.1
    rw [r,Bool.or_false]
  have g : level a t=true := by unfold level pulse;split <;> repeat' first | split | rfl | omega
  rw [g];rfl

theorem Fits.west_at (g : Fits z a) (t i : Nat) :
    run z t (-↑i)=west (level a) i t := by
  induction t using Nat.strongRecOn generalizing i with
  | ind t ih =>
    cases t with
    | zero => exact g i
    | succ t =>
      have past (j : Nat) (l : j≤t) : run z j 0=level a j := ih j (by omega) 0
      cases i with
      | zero =>
        change (run z t (-1) ^^ (run z t 0 || run z t 1))=level a (t+1)
        have e : run z t (-1)=west (level a) 1 t := ih t (by omega) 1
        rw [boundary z a t past,e,west,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
      | succ i =>
        rw [run,Rule30.step,localRule,show -↑(i+1:Nat)-1= -↑(i+2:Nat) by omega,
          show -↑(i+1:Nat)+1= -↑i by omega,ih _ (by omega),ih _ (by omega),ih _ (by omega),
          west,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem Fits.emit (g : Fits z a) (t : Nat) : run z t 0=level a t := g.west_at t 0

theorem Fits.after (g : Fits z a) (n : Nat) :
    Fits (run z (64*n)) (shift a n) := by
  intro i
  rw [g.west_at]
  apply west_congr
  intro j _
  simp [level,shift,show (64*n+j)/64=n+j/64 by omega]

theorem Fits.gate (g : Fits z a) (n : Nat) :
    run z (64*n+46) 1=(!(a n).permit) ∧
    run z (64*n+50) 1=(!(a n).permit ^^ (a n).left) ∧
    run z (64*n+52) 1=(!(a n).permit ^^ (a n).left ^^ (a n).right) ∧
    run z (64*n+55) 1=(a n).out := by
  have f (k : Nat) (l : k≤10) := modeled z a n k 1 l (by omega) (fun t _ => g.emit t)
  have h := (check (a n).permit (a n).left (a n).right (run z (64*n+45) 11)).2.2.2
  exact ⟨(f 1 (by decide)).trans h.1,(f 5 (by decide)).trans h.2.1,
    (f 7 (by decide)).trans h.2.2.1,(f 10 (by decide)).trans h.2.2.2⟩

end Rule30.Two.Grid.Triple
