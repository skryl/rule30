import Rule30.BobbinRelayRailTwinStageRead

/-! Compose records and preserve an arbitrary, common unused tape suffix. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage
open RingScan Carry Shadow.Control Counter
set_option Elab.async false

structure Pair (x : Tape) (n : Nat) (f r : Trace) (i j : Nat) : Prop where
  forward : Primed x n pulse (15*i) f
  backward : At x n (train pulse r j)

def copies (l : Nat) (w : Tape) : Nat → Tape → Tape
  | 0,s => s
  | k+1,s => Rec.concat w l (copies l w k s)

variable {x y w s : Tape} {n l i j k : Nat} {f r u v : Trace}

theorem unpack (h : drop x n=Rec.concat w l s) : Window x n l w ∧ drop x (n+l)=s := by
  refine ⟨fun t ht => (congrFun h t).trans (if_pos ht),?_⟩
  rw [Rec.split,h,Rec.tail]

theorem iterate {p q : Nat}
    (next : ∀ {n i j},2≤n → Pair x n f r i j → Window x n l w →
      Pair x (n+l) f r (i+p) (j+q))
    (hn : 2≤n) (h : Pair x n f r i j) (d : drop x n=copies l w k s) :
    Pair x (n+l*k) f r (i+p*k) (j+q*k) ∧ drop x (n+l*k)=s := by
  induction k generalizing n i j with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact ⟨h,d⟩
  | succ k ih =>
    rw [copies] at d
    obtain ⟨a,b⟩ := unpack d
    have g := ih (by omega) (next hn h a) b
    rw [Nat.mul_succ l,Nat.mul_succ p,Nat.mul_succ q]
    rw [show n+(l*k+l)=n+l+l*k by omega,show i+(p*k+p)=i+p+p*k by omega,
      show j+(q*k+q)=j+q+q*k by omega]
    exact g

theorem start (a b : Bool) (s : Tape) :
    Pair (frame a b s) 46 (marker a) (rear b) 0 0 ∧ drop (frame a b s) 46=s := by
  obtain ⟨h,t⟩ := boot a b s
  exact ⟨⟨h,t⟩,(prepared a b s).2.2⟩

def periodic (l : Nat) (w : Tape) : Tape := fun i => w (i%l)

theorem fixed {l : Nat} (w : Tape) (k : Nat) :
    copies l w k (periodic l w)=periodic l w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [copies,ih]
    funext i
    rw [Rec.concat];split
    · rw [periodic,Nat.mod_eq_of_lt (by assumption)]
    · have t : l≤i := by omega
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le t
      simp [periodic,Nat.add_mod,show l+r-l=r by omega]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage
