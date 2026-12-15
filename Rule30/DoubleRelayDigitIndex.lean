import Rule30.DoubleRelayDigitInput

/-!
The three rightmost marked fronts determine elapsed time, remaining
geometry and magnitude. This makes the instruction reader independent
of the table, starting state and any externally supplied clock.
-/
namespace Rule30.Two.RelayDigit
open Choice.Index (last last_eq)

variable {p : Table} {w b m t : Nat} {q : Label} {z : Row}

private theorem advanceFront (n u : Nat) (a : z n=true)
    (h : ∀ i : Nat, n<i → i≤u → z i=false) (v : n+2*t≤u) :
    run z t (n+t : Nat)=true ∧ ∀ i : Nat, n+t<i → i+t≤u → run z t i=false := by
  induction t with
  | zero =>
    rw [run,Nat.add_zero]
    exact ⟨a,fun i l r => h i l (by omega)⟩
  | succ t ih =>
    obtain ⟨r,g⟩ := ih (by omega)
    rw [run]
    constructor
    · rw [Rule30.step,localRule,show (↑(n+(t+1):Nat):Int)-1=↑(n+t:Nat) by omega,r,
        g _ (by omega) (by omega),
        show (↑(n+(t+1):Nat):Int)+1=↑(n+t+2:Nat) by omega,g _ (by omega) (by omega)]
      rfl
    intro i l s
    rw [Rule30.step,localRule,show (i:Int)-1=↑(i-1:Nat) by omega,g _ (by omega) (by omega),
      g _ (by omega) (by omega),show (i:Int)+1=↑(i+1:Nat) by omega,g _ (by omega) (by omega)]
    rfl

private theorem locator (n t b : Nat) (l : n+t≤b) (a : z n=true)
    (h : ∀ i : Nat, n<i → i≤b+t → z i=false) : last (run z t) b=n+t := by
  have s := advanceFront n (b+t) a h (t:=t) (by omega)
  exact last_eq s.1 l (fun i r u => s.2 i r (by omega))

def locate (z : Row) (b : Nat) :=
  let g := last z b
  let h := last z (g/2)
  let f := last z (h/2)
  let m := (h-f-16)/12
  (m,g-h-36*m-48,f-6*m-8)

theorem found (a : ∀ i : Int, 6*↑m+8≤i →
    z i=decide (i=6*↑m+8 ∨ i=18*↑m+24 ∨ i=tag m w))
    (h : t≤6*m) (l : tag m w+t≤b) : locate (run z t) b=(m,w,t) := by
  unfold tag at *
  have u := locator (54*m+72+w) t b l (z:=z) (by rw [a _ (by omega),decide_eq_true (by omega)])
    (by intro i r _;rw [a _ (by omega),decide_eq_false (by omega)])
  have v := locator (18*m+24) t ((54*m+72+w+t)/2) (by omega) (z:=z)
    (by rw [a _ (by omega),decide_eq_true (by omega)])
    (by intro i r s;rw [a _ (by omega),decide_eq_false (by omega)])
  have f := locator (6*m+8) t ((18*m+24+t)/2) (by omega) (z:=z)
    (by rw [a _ (by omega),decide_eq_true (by omega)])
    (by intro i r s;rw [a _ (by omega),decide_eq_false (by omega)])
  simp only [locate,u,v,f,Prod.mk.injEq]
  omega

def current (z : Row) (b : Nat) :=
  let (m,w,t) := locate z b
  let j := work w
  currentAt z (m-10*slots j-106) j t

def horizon (w : Nat) := 130*(slots (work w)-1)+1

theorem room (p : Table) (w : Nat) : horizon w≤6*size p w := by
  have a := (clear (train p (work w))).1.room
  rw [Feedback.Five.Device.turns,width] at a
  unfold horizon size extent;omega

theorem geometry (p : Table) (w : Nat) (q : Label) (h : t≤horizon w)
    (l : tag (size p w) w+t≤b) :
    locate (run (install p w q) t) b=(size p w,w,t) :=
  found (sites p w q) (Nat.le_trans h (room p w)) l

theorem exact (p : Table) (w : Nat) (q : Label) (h : t≤horizon w)
    (l : tag (size p w) w+t≤b) :
    current (run ((encoding p).row (input w q)) t) b=expected p (work w) q t := by
  rw [installed,current,geometry p w q h l]
  dsimp only
  rw [show size p w-10*slots (work w)-106=pad (train p (work w)) by unfold size extent;omega]
  exact (prepared p w q).exact t

end Rule30.Two.RelayDigit
