import Rule30.CompassCaliperScan

/-!
A measurement round with two heads on the current row.
First, walk both inward until the lower one sees the edge.
Bring the upper probe back to ray −2. At each upper step
move the lower probe outward a fixed number of times.
Remember any coincidence on this return leg.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Caliper
open Center (Edge)

inductive Pull (x : Row) : Int → Int → Int → Int → Prop
  | stop {l u} : x l=true → Pull x l u l u
  | next {l u e r} : x l=false → Pull x (l+1) (u-1) e r → Pull x l u e r

/-- Check the starting positions, then each unit move after the
upper probe has advanced by one. The bound b is fixed by the table. -/
def meet (l u : Int) (b : Nat) :=
  (l==u) || (List.range (b+1)).any fun i => (l-↑i==u+1)

inductive Push (b : Nat) : Int → Int → Int → Bool → Prop
  | stop {l} : Push b l (-2) l (l== -2)
  | next {l u j f} : u≠ -2 → Push b (l-↑b) (u+1) j f →
      Push b l u j (meet l u b || f)

def Stretch (x : Row) (b : Nat) (l : Int) (f : Bool) (j : Int) :=
  ∃ e r, Pull x l (-2) e r ∧ Push b e r j f

variable {x : Row} {l j k u e v r i : Int} {b n : Nat} {f g : Bool}

theorem Pull.unique (a : Pull x l u e r) (h : Pull x l u v i) : e=v ∧ r=i := by
  induction a generalizing v i with
  | stop z => cases h <;> simp_all
  | next z _ ih =>
    cases h with
    | stop a => rw [a] at z;contradiction
    | next _ q => exact ih q

theorem Push.unique (a : Push b l u j f) (h : Push b l u k g) : j=k ∧ f=g := by
  induction a generalizing k g with
  | stop => cases h <;> simp_all
  | next z _ ih =>
    cases h with
    | stop => contradiction
    | next _ q =>
      obtain ⟨rfl,rfl⟩ := ih q
      exact ⟨rfl,rfl⟩

theorem Stretch.unique (a : Stretch x b l f j) (h : Stretch x b l g k) :
    f=g ∧ j=k := by
  obtain ⟨_,_,c,y⟩ := a
  obtain ⟨_,_,d,z⟩ := h
  obtain ⟨rfl,rfl⟩ := c.unique d
  exact (y.unique z).symm

theorem pull (h : Edge x e) (n : Nat) (u : Int) : Pull x (e-↑n) u e (u-↑n) := by
  induction n generalizing u with
  | zero => simp only [Int.ofNat_zero,Int.sub_zero];exact .stop h.1
  | succ n ih =>
    refine .next (h.2 _ (by omega)) ?_
    rw [show e-↑(n+1:Nat)+1=e-↑n by omega,show u-↑(n+1:Nat)=u-1-↑n by omega]
    exact ih _

theorem meeting (l u : Int) (b : Nat) :
    meet l u b=true ↔ u≤l ∧ l≤u+1+↑b := by
  simp only [meet,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,List.mem_range]
  constructor
  · rintro (z|⟨i,h,a⟩) <;> omega
  rintro ⟨h,a⟩
  by_cases g : l=u
  · exact .inl g
  exact .inr ⟨(l-u-1).toNat,by omega,by omega⟩

theorem push (b n : Nat) (a : l≤ -2) :
    Push b l (-2-↑n) (l-↑(b*n)) (decide (-2-↑n≤l)) := by
  induction n generalizing l with
  | zero =>
    simp only [Nat.mul_zero,Int.ofNat_zero,Int.sub_zero]
    rw [show decide (-2≤l)=(l== -2) by
      rw [Bool.eq_iff_iff,decide_eq_true_eq,beq_iff_eq];omega]
    exact .stop
  | succ n ih =>
    have g := ih (l:=l-↑b) (by omega)
    rw [show -2-↑n=(-2:Int)-↑(n+1:Nat)+1 by omega] at g
    have z := Push.next (u:= -2-↑(n+1:Nat)) (by omega) g
    rw [Nat.mul_succ,show l-↑(b*n+b)=l-↑b-↑(b*n) by omega]
    rw [show decide (-2-↑(n+1:Nat)≤l)=(meet l (-2-↑(n+1:Nat)) b ||
        decide (-2-↑(n+1:Nat)+1≤l-↑b)) by
      rw [Bool.eq_iff_iff,Bool.or_eq_true,meeting,decide_eq_true_eq,decide_eq_true_eq];omega]
    exact z

theorem stretch (h : Edge x e) (a : e≤ -2) (b n : Nat) :
    Stretch x b (e-↑n) (decide (-2-↑n≤e)) (e-↑(b*n)) :=
  ⟨_,_,pull h n _,push b n a⟩

inductive Scale (x : Row) : Int → Int → Prop
  | found {l j} : Stretch x 2 l true j → Scale x l j
  | more {l k j} : Stretch x 2 l false k → Scale x k j → Scale x l j

theorem Scale.unique (a : Scale x l j) (h : Scale x l k) : j=k := by
  induction a generalizing k with
  | found z =>
    cases h with
    | found g => exact (z.unique g).2
    | more g _ => have := (z.unique g).1;contradiction
  | more z _ ih =>
    cases h with
    | found g => have := (z.unique g).1;contradiction
    | more g q =>
      obtain rfl := (z.unique g).2
      exact ih q

end Rule30.Rotor.Front.Pair.Compass.Caliper
