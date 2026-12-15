import Rule30.DoubleLiveRouteTripleSwitch

/-!
A physical multiplexer. Site 0 carries four independent levels in
a 96-tick slot. Site 4 exposes the joint test. Site 3 supplies the
selected input itself, so the output never needs a Boolean merge.
-/
namespace Rule30.Two.Grid.Mux
open Double.Live

structure Cell where
  x : Bool
  y : Bool
  yes : Bool
  no : Bool
  deriving DecidableEq

def Cell.out (v : Cell) := if v.x && v.y then v.yes else v.no
def idle : Cell := ⟨true,false,false,false⟩
abbrev Tape := Nat → Cell

def pulse (v : Cell) (k : Nat) :=
  if k=0 then !v.y else if k=4 then v.x
  else if k=8 then !v.yes else if k=10 then !v.no else true

def level (a : Tape) (t : Nat) :=
  if 81≤t%96 then pulse (a (t/96)) (t%96-81) else true

def Fits (z : Row) (a : Tape) := ∀ i : Nat, z (-↑i)=west (level a) i 0

variable {z : Row} {a : Tape}

theorem phase (a : Tape) (n k : Nat) (l : k≤14) :
    level a (96*n+81+k)=pulse (a n) k := by
  rw [level,if_pos (by omega),show (96*n+81+k)/96=n by omega,
    show (96*n+81+k)%96-81=k by omega]

private theorem nine {z : Row} (h : ∀ k<81, run z k 0=true)
    (i t : Nat) (lo : 9*(i+1)≤t) (hi : t≤81) :
    run z t (2*i+1)=false ∧ run z t (2*i+2)=true := by
  induction i generalizing t with
  | zero =>
    have p := Center.reset (x:=z) (i:=0) (t-9) (fun k hk => h _ (by omega))
    rw [show t-9+9=t by omega] at p
    exact p
  | succ i ih =>
    have p := Center.reset (x:=z) (i:=2*i+2) (t-9)
      (fun k hk => (ih _ (by omega) (by omega)).2)
    rw [show t-9+9=t by omega] at p
    simpa only [Int.natCast_succ,show 2*((i:Int)+1)=2*i+2 by omega] using p

private def model (v : Cell) : Nat → Nat → Bool
  | k, 0 => pulse v k
  | 0, i+1 => decide ((i+1)%2=0)
  | k+1, i+1 => localRule (model v k i) (model v k (i+1)) (model v k (i+2))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
private theorem check : ∀ x y p q : Bool,
    let f := model ⟨x,y,p,q⟩
    f 0 1=false ∧ f 4 1=false ∧ f 8 1=false ∧ f 10 1=false ∧
    f 9 4=(!(x && y)) ∧ f 14 3=(if x && y then p else q) := by
  decide +kernel

private theorem modeled (z : Row) (a : Tape) (n k i : Nat)
    (small : k≤14) (bound : k+i≤17)
    (past : ∀ t≤96*n+81+k, run z t 0=level a t) :
    run z (96*n+81+k) i=model (a n) k i := by
  induction k generalizing i with
  | zero =>
    cases i with
    | zero => exact (past _ (by omega)).trans (phase a n 0 (by decide))
    | succ i =>
      have high (t : Nat) (h : t<81) : run (run z (96*n)) t 0=true := by
        rw [← run_add,past _ (by omega),level,if_neg (by omega)]
      have f := nine high (i/2) 81 (by omega) (by decide)
      rw [← run_add] at f
      rw [model]
      by_cases u : (i+1)%2=0
      · rw [decide_eq_true u,show (↑(i+1:Nat):Int)=2*↑(i/2:Nat)+2 by omega]
        exact f.2
      rw [decide_eq_false u,show (↑(i+1:Nat):Int)=2*↑(i/2:Nat)+1 by omega]
      exact f.1
  | succ k ih =>
    cases i with
    | zero => exact (past _ (by omega)).trans (phase a n _ small)
    | succ i =>
      have u (j : Nat) (l : k+j≤17) := ih j (by omega) l (fun t h => past _ (by omega))
      rw [Nat.add_succ,run,Rule30.step,show (↑(i+1:Nat):Int)-1=↑i by omega,
        show (↑(i+1:Nat):Int)+1=↑(i+2:Nat) by omega,
        u _ (by omega),u _ (by omega),u _ (by omega),model]

private theorem boundary (z : Row) (a : Tape) (t : Nat)
    (past : ∀ j≤t, run z j 0=level a j) :
    (run z t 0 || run z t 1)=level a t := by
  rw [past t (Nat.le_refl t)]
  by_cases l : t%96=81 ∨ t%96=85 ∨ t%96=89 ∨ t%96=91
  · let n := t/96
    let k := t%96-81
    have e : 96*n+81+k=t := by unfold k n;omega
    have f := modeled z a n k 1 (by unfold k;omega) (by unfold k;omega)
      (fun j g => past _ (by omega))
    rw [e] at f
    have g := check (a n).x (a n).y (a n).yes (a n).no
    have r : run z t 1=false := by
      apply f.trans
      rcases show k=0 ∨ k=4 ∨ k=8 ∨ k=10 by unfold k;omega with u|u|u|u
      · rw [u];exact g.1
      · rw [u];exact g.2.1
      · rw [u];exact g.2.2.1
      rw [u];exact g.2.2.2.1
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

def column (z : Row) : Train := fun n => run z (96*n+95) 3

theorem Fits.select (g : Fits z a) (n : Nat) :
    run z (96*n+90) 4=(!((a n).x && (a n).y)) ∧ column z n=(a n).out := by
  have f (k i : Nat) (l : k≤14) (u : k+i≤17) :=
    modeled z a n k i l u (fun t _ => g.emit t)
  have h := (check (a n).x (a n).y (a n).yes (a n).no).2.2.2.2
  exact ⟨(f 9 4 (by decide) (by decide)).trans h.1,(f 14 3 (by decide) (by decide)).trans h.2⟩

end Rule30.Two.Grid.Mux
