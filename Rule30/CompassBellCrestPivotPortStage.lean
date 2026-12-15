import Rule30.CompassBellCrestPivotPort

namespace Rule30.HiddenTile.Difference.Pivot.Port
open Ruler (frame)
open Pace Pace.Piece
open Balance (blanks plain)
open Buffer (spanTime wait)
open Turn (tip)

def center (n : Nat) : Int := 10*↑n-14
def edge (n : Nat) : Int := -14-↑(spanTime n)
def terminal (a b : Bool) (n : Nat) : Row := fun i =>
  if i<edge n then rewind a b 0 (spanTime n) (edge n-i-1).toNat
  else lane false 0 (i-center n)

def Final (x : Row) (a b : Bool) (n : Nat) (s : Bool) :=
  Buffer.Signal x (center n) s ∧ ∀ i<center n,x i=terminal a b n i

variable {x : Row} {a b s : Bool} {n t : Nat}

theorem Final.cold (p : Final x a b n s) : Cold x (center n) 0 (blanks n) := by
  have z := Balance.strip (Buffer.flat (j:=center n) (y:=fun i => lane false 0 (i-center n))
    (fun _ _ => rfl) n)
  apply Balance.cold
  intro i hi
  rw [p.2 _ (by omega),terminal,if_neg (by rw [(plain _).1];unfold center edge spanTime;omega)]
  exact z i hi

theorem Final.clock (p : Final x a b n s) (h : t<spanTime n) :
    Strip (frame x t) (edge n) 2 (HiddenTile.clock false t%4) := by
  have m : center n-↑(width (blanks n))=edge n := by
    rw [(plain _).1];unfold center edge spanTime;omega
  by_cases e : t<wait s
  · have g := bottom (p.1.hold p.cold (by omega : t≤wait s)) (p.1.1 _ e)
    rwa [m,(plain _).2.2,Nat.add_zero] at g
  have g := Difference.active (p.1.hot p.cold) (t:=t-wait s)
    (by rw [(plain _).2.1];unfold spanTime at h;omega)
  rw [←Ruler.add,Nat.add_sub_of_le (by omega : wait s≤t),m,(plain _).2.2,Nat.add_zero] at g
  unfold HiddenTile.clock at *
  rwa [show (t-wait s)%17=t%17 by unfold wait at *;omega] at g

theorem Final.arrive (p : Final x a b n s) (u : 0<n) :
    (tip s).On (run x (spanTime n)) (-14) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have c := p.1.hot p.cold
  rw [show blanks (m+1)=blanks m++[middle] by rw [blanks,blanks,List.replicate_succ']] at c
  have f := c.travel
  rw [←Ruler.add,(plain _).1,(plain _).2.1] at f
  have g := (f.strip (68-wait s) (by change 68-wait s≤68;omega)).2
  have l : wait s≤17 := by cases s <;> decide
  rw [←Ruler.add,show wait s+68*m+(68-wait s)=spanTime (m+1) by unfold spanTime;omega,
    show center (m+1)-↑(78*m)-↑(span middle)=edge (m+1) by
      change center (m+1)-↑(78*m)-↑(78:Nat)=_;unfold center edge spanTime;omega] at g
  rw [show tip s=table middle (68-wait s) by cases s <;> rfl]
  obtain ⟨i,hi,q⟩ := g
  refine ⟨i,hi,?_⟩
  intro r hr
  have z := q _ hr
  rwa [frame,edge,show (-14:Int)-↑(spanTime (m+1))+↑r+↑(spanTime (m+1))= -14+↑r by omega] at z

theorem Final.early (p : Final x a b n s) (ht : t<spanTime n) :
    ¬detector.fires (run x t) := by
  rw [fires]
  by_cases e : t<wait s
  · exact clear (p.1.hold p.cold (by omega : t≤wait s)) _
      (by rw [(plain _).1];unfold center;unfold spanTime at ht;omega)
      (by unfold center;unfold spanTime at ht;omega)
  have f := p.1.hot p.cold
  unfold spanTime at ht
  cases s with
  | false =>
    rw [show wait false=0 by rfl,Ruler.origin] at f
    have h := Pivot.middleClear f ht
    rwa [show center n-10*↑n-↑t= -14-↑t by unfold center;omega] at h
  | true =>
    change ¬t<17 at e
    have h := middleClear f (t:=t-17) (by omega)
    rwa [←Ruler.add,show wait true+(t-17)=t by change 17+(t-17)=t;omega,
      show center n-10*↑n-↑(t-17)-17= -14-↑t by unfold center;omega] at h

theorem Final.trace (p : Final x a b n s) (t u : Nat) (eq : t+u=spanTime n) :
    ∀ i : Nat,frame x t (edge n-↑i-1)=rewind a b t u i := by
  induction t generalizing u with
  | zero =>
    intro i
    rw [Ruler.origin,p.2 _ (by unfold center edge spanTime;omega),terminal,
      if_pos (by omega),show (edge n-(edge n-↑i-1)-1).toNat=i by omega,
      show u=spanTime n by omega]
  | succ t ih =>
    have z := ih (u+1) (by omega)
    exact recover (p.clock (by omega)) (y:=rewind a b (t+1) u) z

theorem Final.ready (p : Final x a b n s) : Ready (run x (spanTime n)) a b := by
  have z := p.trace (spanTime n) 0 rfl
  constructor
  · intro i hi
    have f := z (-i-15).toNat
    rw [frame,edge,show -14-↑(spanTime n)-↑(-i-15).toNat-1+↑(spanTime n)=i by
      omega,rewind,target,if_neg (by omega)] at f
    rw [f]
    by_cases p : i%2=0
    · rw [decide_eq_true p,decide_eq_true (by omega)]
    rw [decide_eq_false p,decide_eq_false (by omega)]
  intro i hi
  have f := z (49-i)
  rw [frame,edge,show (-14:Int)-↑(spanTime n)-↑(49-i)-1+↑(spanTime n)= -64+↑i
    by omega,rewind] at f
  have g : ∀a b,∀i : Fin 50,target a b (49-i.val)=(pad a b).testBit i.val := by decide +kernel
  exact f.trans (g a b ⟨i,hi⟩)

end Rule30.HiddenTile.Difference.Pivot.Port
