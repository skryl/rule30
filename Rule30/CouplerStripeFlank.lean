import Rule30.CouplerStripeDyadic

/-! Rows with a Flare left exterior and an alternating right tail.
No such row returns with a displacement at most one site east per tick. -/
namespace Rule30.Coupler.Stripe
open Center.Reverse (word short)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x y z : Row} {a b i : Int} {m n t : Nat}

open Rotor.Front.Pair.Compass.Queue.Flare

def West (x : Row) (a : Int) := ∃p,Base x a p
def East (x : Row) (b : Int) := ∃z,Alt z ∧ Tail x z b
def Prior (x y : Row) :=
  ∃t : Nat,0<t ∧ ∃d : Int,d≤↑t ∧ offset (run y t) d=x

theorem Prior.trans (h : Prior x y) (e : Prior y z) : Prior x z := by
  obtain ⟨t,u,d,g,f⟩ := h
  obtain ⟨r,s,k,l,w⟩ := e
  exact ⟨r+t,by omega,k+d,by omega,followed f w⟩

theorem retreatEast {d : Int} (h : offset (run y t) d=x) (e : East x b) :
    East y (b+d-↑t) := by
  obtain ⟨z,g,j⟩ := e
  refine ⟨offset z (-d),?_,pulls ?_ ?_⟩
  · intro i
    rw [offset,offset,show i+1+(-d)=i+(-d)+1 by omega,g _]
  · intro i
    rw [offset,offset,show i+1+(-d)=i+(-d)+1 by omega,g _]
  intro i l
  have f := congrFun h (i+(-d))
  rw [offset,show i+(-d)+d=i by omega] at f
  exact f.trans (j _ (by omega))

theorem Prior.east (h : Prior x y) (e : East x b) : East y b := by
  obtain ⟨t,_,d,l,w⟩ := h
  obtain ⟨z,g,j⟩ := retreatEast w e
  exact ⟨z,g,fun i f => j _ (by omega)⟩

theorem apart (h : West x a) (e : East x b) : a≤b+143 := by
  obtain ⟨p,f⟩ := h
  obtain ⟨z,g,j⟩ := e
  have k (n : Nat) : z (b+2*↑n)=z b := by
    induction n with
    | zero => simp
    | succ n ih => rw [show b+2*↑(n+1:Nat)=b+2*↑n+2 by omega,g.two,ih]
  apply Classical.byContradiction
  intro d
  have u : z (b+143)=z b := by
    rw [←j _ (by omega),←j _ (by omega),f _ (by omega),f _ (by omega)]
    exact same (by omega)
  rw [show b+143=b+2*↑(71:Nat)+1 by omega,g _,k] at u
  exact (show ∀q : Bool, (!q)=q → False by decide) _ u

theorem noCycle (h : West x a) (e : East x b) : ¬Prior x x := by
  rintro ⟨t,l,d,s,f⟩
  by_cases q : d=↑t
  · subst d
    obtain ⟨p,u⟩ := h
    obtain ⟨z,g,v⟩ := e
    exact incompatible u g v l f
  have r : Slow (Eq x) := by
    rintro y rfl
    exact ⟨t,d,by omega,_,rfl,f⟩
  obtain ⟨m,c,w,y,g,j⟩ := long r rfl (b-a+144).toNat
  subst y
  have v := apart h (retreatEast j e)
  omega

def width (a b : Int) := (b-a).toNat+144

theorem unique (f : West x a) (g : West y a) (h : East x b) (j : East y b)
    (e : word x (a-143) (width a b)=word y (a-143) (width a b)) : x=y := by
  have equal (i : Int) (l : a-143≤i) (u : i≤a+↑(b-a).toNat) : x i=y i := by
    have q := congrArg (fun z => Nat.testBit z (i-(a-143)).toNat) e
    have s : (i-(a-143)).toNat<width a b := by unfold width;omega
    dsimp only at q
    rwa [word_bit _ _ s,word_bit _ _ s,show a-143+↑(i-(a-143)).toNat=i by omega] at q
  let c := a+↑(b-a).toNat
  have k : b≤c := by unfold c;omega
  obtain ⟨p,f⟩ := f
  obtain ⟨q,g⟩ := g
  obtain ⟨u,r,h⟩ := h
  obtain ⟨v,s,j⟩ := j
  funext i
  by_cases l : i<a
  · let d := a-143+(i-a)%143
    have w := equal d (by unfold d;omega) (by unfold d;omega)
    have l' : d<a := by unfold d;omega
    rw [f _ l',g _ l'] at w
    rw [f _ l,g _ l,same (i:=p+(i-a)) (j:=p+(d-a)) (by unfold d;omega),
      same (i:=q+(i-a)) (j:=q+(d-a)) (by unfold d;omega)]
    exact w
  by_cases d : i≤c
  · exact equal i (by omega) d
  have t (n : Nat) : u (c+↑n)=v (c+↑n) := by
    induction n with
    | zero =>
      rw [Int.natCast_zero,Int.add_zero,←h c k,←j c k]
      exact equal _ (by unfold c;omega) (by unfold c;omega)
    | succ n ih =>
      rw [show c+↑(n+1:Nat)=c+↑n+1 by omega,r _,s _,ih]
  rw [h _ (by omega),j _ (by omega),show i=c+↑(i-c).toNat by omega,t]

end Rule30.Coupler.Stripe
