import Rule30.DoubleLiveRouteMixRead

/-!
Prefix theorems for the two real counter scans. Every DECJZ X or
DECJZ Y in the quotient expansion has a corresponding nonzero
probe in this one orbit. The second scan starts at the offset of
the remainder, so failed divisibility tests restore the input.
-/
namespace Rule30.Two.Mix
open Quotient

variable {count m n t r x i : Nat} {p : Program (Fin count)} {z : Row}
  {q : Fin count} {u : Order (Fin count)}

def xTime (count m t r i : Nat) := tick count m t false (unit m r*i)
def yTime (count m t r d rem i : Nat) :=
  tick count m t true (unit m r*(rem+(d+1)*i))

theorem x_prefix (_a : Mixed p) (h : p q=some u) (i v : Nat) :
    Runs p (start (q,v+i)) (i+i/(u.d+1)) ⟨.read q (i%(u.d+1)),v,i/(u.d+1)⟩ := by
  induction i generalizing v with
  | zero => simp [Runs,start,iterateSource]
  | succ i ih =>
    have g := ih (v+1)
    rw [show v+1+i=v+(i+1) by omega] at g
    have w := one p ⟨.read q (i%(u.d+1)),v+1,i/(u.d+1)⟩
    simp only [step,code,h,scan,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel] at w
    have m := Nat.mod_add_div i (u.d+1)
    have l := Nat.mod_lt i (show 0<u.d+1 by omega)
    by_cases e : i%(u.d+1)=u.d
    · rw [if_pos e] at w
      have f : Runs p ⟨.save q,v,i/(u.d+1)⟩ 1 ⟨.read q 0,v,i/(u.d+1)+1⟩ := rfl
      have f' : i+1=(u.d+1)*(i/(u.d+1)+1) := by rw [Nat.mul_succ];omega
      rw [show (i+1)%(u.d+1)=0 by rw [f',Nat.mul_mod_right],
        show (i+1)/(u.d+1)=i/(u.d+1)+1 by rw [f',Nat.mul_div_cancel_left _ (by omega)],
        show i+1+(i/(u.d+1)+1)=i+i/(u.d+1)+1+1 by omega]
      exact (g.then w).then f
    rw [if_neg e] at w
    have f : i+1=(u.d+1)*(i/(u.d+1))+(i%(u.d+1)+1) := by omega
    have b : i%(u.d+1)+1<u.d+1 := by omega
    rw [show (i+1)%(u.d+1)=i%(u.d+1)+1 by rw [f,Nat.mul_add_mod,Nat.mod_eq_of_lt b],
      show (i+1)/(u.d+1)=i/(u.d+1) by
        rw [f,Nat.mul_add_div (by omega),Nat.div_eq_of_lt b,Nat.add_zero],
      show i+1+i/(u.d+1)=i+i/(u.d+1)+1 by omega]
    exact g.then w

theorem y_prefix (h : p q=some u) (ok : Bool) (i v rem : Nat) :
    Runs p ⟨.take q ok,rem,v+i⟩ (i*(u.rate ok+2))
      ⟨.take q ok,rem+(u.rate ok+1)*i,v⟩ := by
  induction i generalizing v with
  | zero => simp [Runs,iterateSource]
  | succ i ih =>
    let y := rem+(u.rate ok+1)*i
    have g := ih (v+1)
    rw [show v+1+i=v+(i+1) by omega] at g
    have w : Runs p ⟨.take q ok,y,v+1⟩ 1 ⟨credit q ok (u.rate ok+1),y,v⟩ := by
      simp [Runs,iterateSource,step,code,h,credit]
    rw [Nat.succ_mul,Nat.mul_succ (u.rate ok+1) i,← Nat.add_assoc rem]
    have f := g.then (w.then (rewards p q ok (u.rate ok+1) y v))
    rw [show 1+(u.rate ok+1)=u.rate ok+2 by omega] at f
    exact f

def yCost (u : Order (Fin count)) (x i : Nat) :=
  x+x/(u.d+1)+1+x%(u.d+1)+i*(u.rate (u.accept x)+2)

theorem y_reached (h : p q=some u) (b : i≤x/(u.d+1)) :
    Runs p (start (q,x)) (yCost u x i)
      ⟨.take q (u.accept x), x%(u.d+1)+(u.rate (u.accept x)+1)*i, x/(u.d+1)-i⟩ := by
  let rem := x%(u.d+1)
  let j := x/(u.d+1)
  have g := ((divide h x).then (empty h rem j)).then
    (rewards p q (u.accept x) rem 0 j)
  rw [Nat.zero_add] at g
  have w := y_prefix h (u.accept x) i (j-i) rem
  rw [Nat.sub_add_cancel b] at w
  exact g.then w

theorem Ready.x_test (b : Ready p m n z) (g : t<horizon count m) (w : At m n x r)
    (l : i≤x) :
    Scale.Stripes.positive (run z (xTime count m t r i))=decide (0<x-i) := by
  have h := Nat.mul_le_mul_left (unit m r) l
  rw [w.amount] at h
  have f := room b.fit
  have y := positive m m.log2
  change 0<stretch m at y
  rw [xTime,b.read g false (by omega),← w.amount,decide_eq_decide,Nat.mul_lt_mul_left
    (positive _ _)]
  omega

theorem Ready.y_test (b : Ready p m n z) (g : t<horizon count m) (w : At m n x r)
    (d : Nat) (l : i≤x/(d+1)) :
    Scale.Stripes.positive (run z (yTime count m t r d (x%(d+1)) i))=decide (0<x/(d+1)-i) := by
  have h := Nat.mul_le_mul_left (unit m r)
    (Nat.add_le_add_left (Nat.mul_le_mul_left (d+1) l) (x%(d+1)))
  rw [Nat.mod_add_div,w.amount] at h
  have f := room b.fit
  have y := positive m m.log2
  change 0<stretch m at y
  rw [yTime,b.read g true (by omega),← w.amount,decide_eq_decide,Nat.mul_lt_mul_left (positive _ _)]
  have e := Nat.mod_add_div x (d+1)
  have v := Nat.mul_lt_mul_left (b:=i) (c:=x/(d+1)) (show 0<d+1 by omega)
  omega

theorem Ready.x_prefix (b : Ready p m n z) (a : Mixed p) (g : t<horizon count m)
    (h : p q=some u) (w : At m n x r) (l : i≤x) :
    Runs p (start (q,x)) (i+i/(u.d+1)) ⟨.read q (i%(u.d+1)),x-i,i/(u.d+1)⟩ ∧
    Scale.Stripes.positive (run z (xTime count m t r i))=decide (0<x-i) := by
  have f := Mix.x_prefix a h i (x-i)
  rw [Nat.sub_add_cancel l] at f
  exact ⟨f,b.x_test g w l⟩

theorem Ready.y_prefix (b : Ready p m n z) (g : t<horizon count m)
    (h : p q=some u) (w : At m n x r) (l : i≤x/(u.d+1)) :
    Runs p (start (q,x)) (yCost u x i)
      ⟨.take q (u.accept x), x%(u.d+1)+(u.rate (u.accept x)+1)*i, x/(u.d+1)-i⟩ ∧
    Scale.Stripes.positive (run z (yTime count m t r u.d (x%(u.d+1)) i))=
      decide (0<x/(u.d+1)-i) :=
  ⟨y_reached h l,b.y_test g w _ l⟩

end Rule30.Two.Mix
