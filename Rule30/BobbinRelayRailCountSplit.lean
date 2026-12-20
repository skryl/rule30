import Rule30.BobbinRelayRailCountSocket

/-!
Separate physical initialization of the operand and query. The first
half of the control word encodes data. The remaining common instructions
allow the finite influence of that encoding to end before the first
query-dependent ray.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch.Fixed
open RingScan Shadow.Control
set_option Elab.async false

variable {x y : Tape} {n : Nat}

theorem blockFront (h : ∀ i<n,x i=y i) (b : Bool) :
    ∀ i<60+n,block b x i=block b y i := by
  have p (j : Nat) (l : j<32+n) : panel b x j=panel b y j := by
    simp only [panel,Rec.concat]
    split
    · rfl
    split
    · rfl
    exact h _ (by omega)
  intro i hi
  simp only [block,Rec.concat]
  split
  · rfl
  exact fillLocalMany p _ _ (by omega)

theorem blockBack (h : ∀ i≥n,x i=y i) (a b : Bool) :
    ∀ i≥76+n,block a x i=block b y i := by
  intro i hi
  have t := Rail.shifted (x:=x) (y:=y) (m:=n) (n:=0)
    (by simpa only [Nat.zero_add]) 8 (i-60) (by omega)
  rw [Nat.zero_add] at t
  rw [show i=60+(i-60) by omega,far _ _ _ (by omega),far _ _ _ (by omega),t]

theorem front (g : Program) (j m : Nat) (h : ∀ i<n,x i=y i) :
    ∀ i<60*m+n,charge g j m x i=charge g j m y i := by
  induction m generalizing x y n with
  | zero => simpa [charge] using h
  | succ m ih =>
    rw [show 60*(m+1)+n=60*m+(60+n) by omega]
    exact ih (blockFront h (g (j+m)))

theorem back (f g : Program) (j m : Nat) (h : ∀ i≥n,x i=y i) :
    ∀ i≥76*m+n,charge f j m x i=charge g j m y i := by
  induction m generalizing x y n with
  | zero => simpa [charge] using h
  | succ m ih =>
    rw [show 76*(m+1)+n=76*m+(76+n) by omega]
    exact ih (blockBack h (f (j+m)) (g (j+m)))

theorem split (g : Program) (j m k : Nat) (s : Tape) :
    charge g j (m+k) s=charge g j m (charge g (j+m) k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [←Nat.add_assoc,charge,ih,←Nat.add_assoc j m k];rfl

theorem common (N i k : Nat) (s : Tape) :
    charge (bits N i) (9*N) k s=charge (fun _ => true) (9*N) k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    have b : bits N i (9*N+k)=true := by simp [bits];omega
    rw [charge,b,ih];rfl

def cut (N : Nat) := 7+1080*N
def operand (N i : Nat) := Rec.concat (seed N i 0) (cut N) dark
def query (N q : Nat) := drop (seed N 0 q) (cut N)
def combine (N : Nat) (x y : Tape) := Rec.concat x (cut N) y

theorem left (N i q j : Nat) (hj : j<cut N) : seed N i q j=operand N i j := by
  rw [operand,Rec.concat,if_pos hj]
  unfold cut at hj
  have h : j<width N := by unfold width;omega
  simp only [seed,Rec.concat,if_pos h,plan,init]
  split
  · rfl
  exact front _ _ _ (n:=0) (fun _ l => by omega) _ (by omega)

theorem right (N i q j : Nat) (hj : cut N≤j) : seed N i q j=seed N 0 q j := by
  unfold cut at hj
  by_cases l : j<width N
  · simp only [seed,Rec.concat,if_pos l,plan,init,if_neg (show ¬j<7 by omega)]
    rw [show 18*N=9*N+9*N by omega,split,split (bits N 0),Nat.zero_add,
      common,common N 0]
    exact back _ _ _ _ (n:=0) (fun _ _ => rfl) _ (by omega)
  simp [seed,Rec.concat,l]

theorem disjoint (N i q : Nat) : seed N i q=combine N (operand N i) (query N q) := by
  funext j
  rw [combine,Rec.concat]
  split
  · exact left _ _ _ _ (by assumption)
  rw [query,drop,show cut N+(j-cut N)=j by omega,right N i q j (by omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch.Fixed
