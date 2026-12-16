import Rule30.PentaKeelJob

/-! Seven equal-width binary fields below two leading bits. The first
field supplies the phase, and a leading 11 marks completion. -/
namespace Rule30.Penta.Keel
set_option Elab.async false

def put (B h : Nat) : List Nat → Nat
  | [] => h
  | x::v => x+B*put B h v

def get (B : Nat) : Nat → Nat → List Nat
  | _,0 => []
  | t,n+1 => t%B::get B (t/B) n

def ceiling : List Nat → Nat
  | [] => 0
  | x::v => max x (ceiling v)

theorem roundTrip (B h : Nat) (v : List Nat) (b : ceiling v<B) :
    get B (put B h v) v.length=v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [ceiling] at b
    rw [put,List.length_cons,get,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : a<B),Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt (by omega : a<B),Nat.zero_add,ih (by omega)]

theorem extent (B h : Nat) (v : List Nat) (b : ceiling v<B) :
    B^v.length*h≤put B h v ∧ put B h v<B^v.length*(h+1) := by
  induction v with
  | nil => simp [put]
  | cons a v ih =>
    rw [ceiling] at b
    obtain ⟨f,g⟩ := ih (by omega)
    have s := Nat.mul_le_mul_left B f
    have z := Nat.mul_le_mul_left B g
    rw [Nat.mul_succ] at z
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm _ B,
      Nat.mul_assoc,Nat.mul_assoc,put]
    omega

def width (u : Nat) := u.log2/7

def size (u : Nat) (c : Job) :=
  max (width u+1) (max ((ceiling (fields c)).log2+1) (c.r+1))

def stamp (u : Nat) (c : Job) :=
  put (2^(size u c)) (2+(done c).toNat) (fields c)

def unpacked (t : Nat) := get (2^(width t)) t 7
def decode (t : Nat) := if t=0 then start else assemble (unpacked t)
def alarm (t : Nat) := decide (3*2^(7*width t)≤t)

theorem enough (u : Nat) (c : Job) : ceiling (fields c)<2^size u c := by
  by_cases x : ceiling (fields c)=0
  · rw [x];exact Nat.two_pow_pos _
  rw [←Nat.log2_lt x];unfold size;omega

theorem interval (u : Nat) (c : Job) :
    let A := 2^(7*size u c)
    A*(2+(done c).toNat)≤stamp u c ∧ stamp u c<A*(2+(done c).toNat+1) := by
  have h := extent _ (2+(done c).toNat) _ (enough u c)
  rw [show (fields c).length=7 from rfl,←Nat.pow_mul,Nat.mul_comm (size u c)] at h
  exact h

theorem digits (u : Nat) (c : Job) : (stamp u c).log2=7*size u c+1 := by
  have l : (done c).toNat≤1 := by cases done c <;> decide
  obtain ⟨f,g⟩ := interval u c
  have a := Nat.mul_le_mul_left (2^(7*size u c))
    (show 2≤2+(done c).toNat by omega)
  have b := Nat.mul_le_mul_left (2^(7*size u c))
    (show 2+(done c).toNat+1≤4 by omega)
  have h : 2^(7*size u c+1)≤stamp u c := by rw [Nat.pow_succ];omega
  have z : stamp u c≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) h)
  have d : stamp u c<2^(7*size u c+2) := by
    rw [Nat.pow_add,show 2^2=4 by decide];omega
  have x := (Nat.le_log2 z).mpr h
  have y := (Nat.log2_lt z).mpr d
  omega

theorem measure (u : Nat) (c : Job) : width (stamp u c)=size u c := by
  rw [width,digits];omega

theorem later (u : Nat) (c : Job) : u<stamp u c := by
  apply Nat.lt_of_not_ge
  intro h
  have g : (stamp u c).log2≤u.log2 := by
    have z : stamp u c≠0 := by intro f;have := digits u c;rw [f,Nat.log2_zero] at this;omega
    exact (Nat.le_log2 (show u≠0 by omega)).mpr (Nat.le_trans (Nat.log2_self_le z) h)
  rw [digits,size,width] at g
  omega

theorem read (u : Nat) (c : Job) : decode (stamp u c)=c := by
  have b := later u c
  rw [decode,if_neg (by omega),unpacked,measure]
  have h := roundTrip _ (2+(done c).toNat) _ (enough u c)
  rw [show (fields c).length=7 from rfl] at h
  rw [stamp,h,restore]

theorem leading (u : Nat) (c : Job) : alarm (stamp u c)=done c := by
  obtain ⟨f,g⟩ := interval u c
  rw [alarm,measure,Nat.mul_comm 3]
  cases a : done c
  · rw [a] at g
    exact decide_eq_false (Nat.not_le_of_gt g)
  · rw [a] at f
    exact decide_eq_true f

theorem aligned (u : Nat) (c : Job) :
    ∃ n,stamp u c=phase c+2^(c.r+1)*n := by
  obtain ⟨n,h⟩ := Nat.pow_dvd_pow 2 (show c.r+1≤size u c by unfold size;omega)
  unfold stamp
  rw [fields]
  rw [put,h,Nat.mul_assoc]
  exact ⟨_,rfl⟩

end Rule30.Penta.Keel
