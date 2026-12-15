import Rule30.ForwardLoomDialOrder

/-! The same rate tests all balanced inputs and a second group
of independent phase shifts. No generated bit values
or live launch times are used in selecting the perturbations. -/
namespace Rule30.SparseTag.Ratio.Dial
open ForwardLoom.Dial
open ForwardLoom.Lens (factor confirmed)
open Rotor.Front.Pair.Compass.Queue (launch)
open Lens (panel)

variable (n : Nat)

def negative (m : Nat) : Trial := ⟨order m,launch 0 (silent n m)+age n,false⟩
def defects (i : Nat) := 3*i+1
def lag (h : Nat) := 2^(address n+4)-2^h
def flipAt (i : Nat) : Trial := ⟨defects i,rank n+lag n (defects i),false⟩
def lower := size n+1
def lengthOf := index n-lower n-1
def late (i : Nat) := flipAt n (lower n+i)
def rows := series (negative n) (2*(n+1)+1)++series (late n) (lengthOf n)
def selected := compile (panel n) (address n+1) (rows n)
def rate := factor (selected n)
def value (e : Nat) :=
  (panel n).row (rate n*(e+age n)) ((panel n).tap (address n+1))

theorem bounds : size n+2≤index n ∧ 42*(2*(n+1))+4<defects (lower n) := by
  unfold defects lower index size
  omega

theorem resolve {h : Nat} (l : h≤address n+1) :
    ∃r,lag n h=2^h*r ∧ r%2=1 := by
  obtain ⟨m,a⟩ := Nat.pow_dvd_pow 2 (by omega : h+1≤address n+4)
  have g : 0<2^(address n+4) := Nat.two_pow_pos _
  have u : 0<m := Nat.pos_of_ne_zero (fun z => by rw [z,Nat.mul_zero] at a;omega)
  refine ⟨2*m-1,?_,by omega⟩
  rw [lag,a,Nat.pow_succ,Nat.mul_assoc,Nat.mul_sub (2^h),Nat.mul_one]

theorem checks (i : Nat) (l : i<lengthOf n) :
    (late n i).valid (address n+1) := by
  let h := defects (lower n+i)
  have p : h+4≤address n+1 := by unfold h defects address;unfold lengthOf at l;omega
  obtain ⟨m,u⟩ := center n (h+1) (by omega)
  obtain ⟨r,g,w⟩ := resolve n (by omega : h≤address n+1)
  refine ⟨p,2*m+r,?_,by omega⟩
  change rank n+lag n h=2^h*(2*m+r)
  rw [u,g,Nat.pow_succ,Nat.mul_assoc,Nat.mul_add]

theorem valid : clear (rows n) (address n+1) := by
  unfold rows
  apply ForwardLoom.Dial.join
  · apply seriesClear
    · intro m l
      exact ⟨show 42*m+4+4≤address n+1 by unfold address index size;omega,
        sample n m (by omega)⟩
    intro i j h
    change 42*i+4<42*j+4
    omega
  · apply seriesClear (checks n)
    intro i j h
    change 3*(lower n+i)+1<3*(lower n+j)+1
    omega
  intro a l b t
  obtain ⟨i,u,rfl⟩ := ofSeries l
  obtain ⟨j,v,rfl⟩ := ofSeries t
  change 42*i+4<3*(lower n+j)+1
  have w := (bounds n).2
  unfold defects at w
  omega

theorem on : value n (launch 0 (raw n true))=true := by
  let v := [false,false,false]++stream (Depth.arm ((3*half n+1)/2) false++
    Depth.group ((half n+1)/2))
  rw [value,arrival,show payload n=true::v from rfl,address]
  have y := confirmed (panel n) (Lens.all n (Nat.le_refl (index n))) v (selected n)
  rw [ForwardLoom.Glass.slot] at y
  exact y

theorem off {m : Nat} (l : m≤2*(n+1)) : value n (launch 0 (silent n m))=false :=
  sound (panel n) (address n+1) (valid n) (negative n m)
    (List.mem_append_left _ (seriesAt _ (by omega)))

theorem lost {i : Nat} (a : size n<i) (b : i+1<index n) :
    value n (launch 0 (raw n true)+lag n (defects i))=false := by
  have h : flipAt n i∈rows n := by
    apply List.mem_append_right
    have l : i-lower n<lengthOf n := by unfold lengthOf lower;omega
    have e := seriesAt (late n) l
    rw [late,show lower n+(i-lower n)=i by unfold lower;omega] at e
    exact e
  rw [value,Nat.add_right_comm _ (lag n (defects i)),show launch 0 (raw n true)+age n=rank n
    from arrival n]
  exact sound (panel n) (address n+1) (valid n) (flipAt n i) h

end Rule30.SparseTag.Ratio.Dial
