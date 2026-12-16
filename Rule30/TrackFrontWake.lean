import Rule30.TrackFrontTower

namespace Rule30.TrackFront.Wake
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Edge)
set_option maxRecDepth 4096
set_option Elab.async false
set_option maxHeartbeats 480000

variable {x : Row} {a d e i j p q m : Int} {t : Nat}

/-! Pull spatial repetitions back one tick, with a quantitative bound
on both the loss of width and possible period growth. -/

def Tile (x : Row) (d e p : Int) :=
  ∀i,d≤i → i≤e → x (i+p)=x i

def Pair (x : Row) (i p : Int) :=
  x (i+p)=x i ∧ x (i+1+p)=x (i+1)

theorem prior (h : Tile (step x) d e p) (u : Pair x i p) (l : d≤i)
    (b : i≤e) : Pair x (i-1) p := by
  have f := h i l b
  rw [step,step,u.1,show i+p+1=i+1+p by omega,u.2,
    show i+p-1=i-1+p by omega] at f
  refine ⟨?_,by simpa using u.1⟩
  exact (show ∀a b c s : Bool,localRule a c s=localRule b c s → a=b
    by decide) _ _ _ _ f

theorem expand (h : Tile (step x) d e p) (u : Pair x i p)
    (b : i≤e) : Tile x (d-1) i p := by
  intro j fj gj
  have walk : ∀n : Nat, d-1≤i-↑n → Pair x (i-↑n) p := by
    intro n
    induction n with
    | zero => intro _;simpa using u
    | succ n ih =>
      intro l
      rw [show i-↑(n+1:Nat)=i-↑n-1 by omega]
      exact prior h (ih (by omega)) (by omega) (by omega)
  have r := walk (i-j).toNat (by omega)
  rw [show i-↑(i-j).toNat=j by omega] at r
  exact r.1

def duo (x : Row) (i : Int) := (x i,x (i+1))

private theorem repeatFive : ∀a b c f g : Bool × Bool,
    a=b ∨ a=c ∨ a=f ∨ a=g ∨ b=c ∨ b=f ∨ b=g ∨ c=f ∨ c=g ∨ f=g := by
  rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩ ⟨g,h⟩ ⟨i,j⟩
  revert a b c d e f g h i j
  decide +kernel

theorem repeated (x : Row) (i : Int) (s : 0<p) :
    ∃j q, i≤j ∧ j+q≤i+4*p ∧ (q=p ∨ q=2*p ∨ q=3*p ∨ q=4*p) ∧ Pair x j q := by
  have f := repeatFive (duo x i) (duo x (i+p)) (duo x (i+2*p)) (duo x (i+3*p))
    (duo x (i+4*p))
  have c : ∀ a b,duo x a=duo x b → Pair x a (b-a) := by
    intro a b g
    rw [Pair,show a+(b-a)=b by omega,show a+1+(b-a)=b+1 by omega]
    exact ⟨(congrArg Prod.fst g).symm,(congrArg Prod.snd g).symm⟩
  rcases f with v|v|v|v|v|v|v|v|v|v <;>
    refine ⟨_,_,?_,?_,?_,c _ _ v⟩ <;> omega

theorem back (s : 0<p) (l : p≤m) (f : Tile (step x) d (e+4*m) p) :
    ∃q,0<q ∧ q≤4*m ∧ Tile x (d-1) e q := by
  obtain ⟨j,q,u,v,b,r⟩ := repeated x e s
  refine ⟨q,by omega,by omega,?_⟩
  have t : Tile (step x) d j q := by
    intro i h g
    rcases b with b|b|b|b <;> rw [b]
    · exact f i h (by omega)
    · rw [show i+2*p=i+p+p by omega,f _ (by omega) (by omega),f i h (by omega)]
    · rw [show i+3*p=i+p+p+p by omega,f _ (by omega) (by omega),
        f _ (by omega) (by omega),f i h (by omega)]
    rw [show i+4*p=i+p+p+p+p by omega,f _ (by omega) (by omega),
      f _ (by omega) (by omega),f _ (by omega) (by omega),f i h (by omega)]
  exact fun i h g => expand t r (by omega) i h (by omega)

end Rule30.TrackFront.Wake
