import Rule30.DoubleRelayBobbinTrackLatchFinite

/-! Equal residues suffice, including when the original pulse at tick zero
is retained. No clock translation or rescaling is needed here. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Silence
open FiniteDriver
set_option Elab.async false

variable {p a b c d : Nat}

theorem plus (u : a%p=b%p) (v : c%p=d%p) : (a+c)%p=(b+d)%p := by
  rw [Nat.add_mod,Nat.add_mod b d,u,v]

theorem times (u : a%p=b%p) (v : c%p=d%p) : (a*c)%p=(b*d)%p := by
  rw [Nat.mul_mod,Nat.mul_mod b d,u,v]

theorem cancel (u : (a+c)%p=(b+d)%p) (v : c%p=d%p) : a%p=b%p := by
  have h := Nat.mod_add_div (a+c) p
  have g := Nat.mod_add_div (b+d) p
  have s := Nat.mod_add_div c p
  have t := Nat.mod_add_div d p
  have y : a+p*((b+d)/p)+p*(c/p)=b+p*((a+c)/p)+p*(d/p) := by omega
  have z := congrArg (fun x : Nat => x%p) y
  dsimp only at z
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at z
  exact z

theorem minus (u : a%p=b%p) (v : c%p=d%p) (x : c≤a) (y : d≤b) :
    (a-c)%p=(b-d)%p := by
  apply cancel _ v
  rw [Nat.sub_add_cancel x,Nat.sub_add_cancel y,u]

variable (m : Machine) {f g : Nat → Nat}

theorem same_packet (q : m.state.Val) (a b : Nat) (l : size m<a) (r : size m<b)
    (h : a%common (size m)=b%common (size m)) : packet m q a=packet m q b := by
  let x : Mark m := (m.next q true,m.out q true)
  by_cases y : a≤b
  · have z := many m x (a-1) (b-a) (by omega) (multiple h)
    rw [show a-1+(b-a)=b-1 by omega] at z
    exact z.symm
  have z := many m x (b-1) (a-b) (by omega) (multiple h.symm)
  rw [show b-1+(a-b)=a-1 by omega] at z
  exact z

theorem by_residue (x : f 0=0) (y : g 0=0) (a : ∀i,f i+size m<f (i+1))
    (b : ∀i,g i+size m<g (i+1)) (c : ∀i,f i%common (size m)=g i%common (size m)) :
    Same m f g := by
  have p : Strict f := fun i => by have := a i;omega
  have q : Strict g := fun i => by have := b i;omega
  have d (i : Nat) (e : state m f i=state m g i) :
      packet m (state m f i) (f (i+1)-f i)=packet m (state m g i) (g (i+1)-g i) := by
    rw [e]
    exact same_packet m _ _ _ (by have := a i;omega) (by have := b i;omega)
      (minus (c (i+1)) (c i) (Nat.le_of_lt (p i)) (Nat.le_of_lt (q i)))
  have u (i : Nat) : state m f i=state m g i := by
    induction i with
    | zero => rw [state,state,x,y];rfl
    | succ i ih => rw [←(next m p i).1,←(next m q i).1,d i ih]
  have v (i : Nat) : alarms m f i ↔ alarms m g i := by
    rw [←(next m p i).2,←(next m q i).2,d i (u i)]
  exact ⟨u,v,by rw [occurs m p x,occurs m q y];exact exists_congr v⟩

def power (j : Nat) := 2^(24*j)

theorem power_add (i j : Nat) : power (i+j)=power i*power j := by
  rw [power,power,power,Nat.mul_add,Nat.pow_add]

structure Stable (p d : Nat) : Prop where
  pos : 0<d
  same : ∀n,d≤n → power (n+d)%p=power n%p

theorem Stable.block (h : Stable p d) (n : Nat) : power (d*(n+1))%p=power d%p := by
  induction n with
  | zero => rw [Nat.mul_one]
  | succ n ih =>
    rw [Nat.mul_succ,h.same _ (by rw [Nat.mul_succ];omega),ih]

theorem stable (p : Nat) (h : 0<p) : ∃d,Stable p d := by
  obtain ⟨i,j,l,_,y⟩ := Cascade.duplicate p (fun n => power n%p) (fun _ => Nat.mod_lt _ h)
  let k := j-i
  have a : 0<k := by unfold k;omega
  have b (n : Nat) (w : i≤n) : power (n+k)%p=power n%p := by
    rw [show n+k=j+(n-i) by unfold k;omega,power_add]
    conv => rhs;rw [show n=i+(n-i) by omega,power_add]
    exact times y.symm rfl
  refine ⟨k*(i+1),Nat.mul_pos a (Nat.succ_pos _),?_⟩
  intro n c
  have e : i≤n := Nat.le_trans (Nat.le_succ i) (Nat.le_trans
    (Nat.le_mul_of_pos_left (i+1) a) c)
  have f (z : Nat) : power (n+k*z)%p=power n%p := by
    induction z with
    | zero => rw [Nat.mul_zero,Nat.add_zero]
    | succ z ih => rw [Nat.mul_succ,←Nat.add_assoc,b _ (by omega),ih]
  exact f (i+1)

end Rule30.DoubleRelay.Bobbin.Track.Latch.Silence
