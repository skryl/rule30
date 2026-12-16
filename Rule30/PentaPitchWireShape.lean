import Rule30.PentaInputCue

/-! A single auxiliary line for m=D(k+N). The shift index n
decreases by one each tick. Each physical site holds finitely
many bits independent of N. -/
namespace Rule30.Penta.Pitch.Wire
set_option Elab.async false

def stride (D : Nat) := 21*D-39
def delay (D N : Nat) := 21*(D*N)-8
def offset (D N : Nat) (n : Int) := (n-↑(delay D N)).toNat
def index (D N k : Nat) : Int := ↑(delay D N)+↑(stride D*k)
def target (D N k : Nat) := D*(k+N)
def send (k : Nat) := 39*k+8
def pin (k : Nat) : Int := -18*↑k-1
def contact (m : Nat) : Int := -18*↑m
def site (D N : Nat) (n : Int) : Int :=
  if n<↑(delay D N) then -1+min n (↑(delay D N)-n)
  else -1-↑(18*offset D N n/stride D)

def tap (D N : Nat) (n : Int) :=
  ↑(delay D N)≤n ∧ offset D N n%stride D=0
instance (D N : Nat) (n : Int) : Decidable (tap D N n) := by unfold tap;infer_instance

variable {D N : Nat}

theorem size (d : 3≤D) : 24≤stride D := by unfold stride;omega

theorem length (d : 3≤D) (h : 1≤N) : 55≤delay D N := by
  have s : 3≤D*N := by
    have := Nat.mul_le_mul d h;omega
  unfold delay;omega

theorem atPin (d : 3≤D) (N k : Nat) :
    site D N (index D N k)=pin k := by
  have u := size d
  rw [site,if_neg (by unfold index;omega),
    show offset D N (index D N k)=stride D*k by unfold offset index;omega,
    show 18*(stride D*k)=stride D*(18*k) by
      rw [←Nat.mul_assoc,Nat.mul_comm 18,Nat.mul_assoc],
    Nat.mul_div_cancel_left _ (by omega)]
  unfold pin;omega

theorem entrance (d : 3≤D) (N k : Nat) (n : Int) :
    tap D N n ∧ site D N n=pin k ↔ n=index D N k := by
  have u := size d
  constructor
  · rintro ⟨⟨b,e⟩,g⟩
    let j := offset D N n/stride D
    have a : stride D*j=offset D N n :=
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero e)
    have z : n=index D N j := by
      rw [index,a];unfold offset;omega
    rw [z,atPin d] at g
    unfold pin at g
    rwa [show j=k by omega] at z
  rintro rfl
  refine ⟨⟨by unfold index;omega,?_⟩,atPin d _ _⟩
  rw [show offset D N (index D N k)=stride D*k by unfold offset index;omega,
    Nat.mul_mod_right]

theorem atContact (d : 3≤D) (h : 1≤N) (m : Nat) :
    site D N (contact m)=pin m := by
  have := length d h
  unfold site contact pin
  split <;> omega

theorem speed (d : 3≤D) (h : 1≤N) (n : Int) :
    site D N n-1≤site D N (n-1) ∧ site D N (n-1)≤site D N n+1 := by
  have u := size d
  have l := length d h
  by_cases b : n<↑(delay D N)
  · rw [site,site,if_pos b,if_pos (by omega)]
    omega
  by_cases z : n=↑(delay D N)
  · rw [site,site,if_neg b,if_pos (by omega),show offset D N n=0 by unfold offset;omega,
      Nat.mul_zero,Nat.zero_div];omega
  have e : 18*offset D N n=18*offset D N (n-1)+18 := by unfold offset;omega
  have v : 18*offset D N (n-1)≤18*offset D N n := by omega
  have g : 18*offset D N n≤18*offset D N (n-1)+stride D := by omega
  have mono {a b : Nat} (e : a≤b) : a/stride D≤b/stride D :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_trans (Nat.div_mul_le_self _ _) e)
  have q := mono v
  have r := mono g
  rw [Nat.add_div_right _ (by omega)] at r
  rw [site,site,if_neg b,if_neg (by omega)];omega

theorem duration (d : 3≤D) (h : 1≤N) (k : Nat) :
    ↑(send k)+index D N k=21*↑(target D N k) ∧ send k<39*target D N k := by
  have a : stride D+39=21*D := by unfold stride;omega
  have b : delay D N+8=21*(D*N) := by have := length d h;unfold delay at *;omega
  have s := congrArg (fun x : Nat => x*k) a
  simp only [Nat.add_mul,Nat.mul_assoc] at s
  rw [target,Nat.mul_add,index,send];omega

theorem through (d : 3≤D) (h : 1≤N) (k : Nat) :
    send k+stride D*k+delay D N+18*target D N k=39*target D N k := by
  have := (duration d h k).1;unfold index at this;omega

end Rule30.Penta.Pitch.Wire
