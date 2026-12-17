import Rule30.PentaTollEastStrikeGridFifoCadenceRing

/-! The existing phase-five path separates every finite eastern
patch from every nonconstant periodic tail of period one modulo
three. The deliberately long visits to each ray meet any positive
temporal period, even a non-dyadic one. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Ring
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1450

theorem dwell (j : Int) (s p cut : Nat) (b : 0<p) (g : s%7=5) (h : p%7=0) :
    ∃v : Nat,cut<s+p*v ∧ (s+p*v)%7=5 ∧ axis (s+p*v)=j ∧ Sync.site (s+p*v)=j+↑(s+p*v:Nat) := by
  let q := block j 0 (s+p) cut
  let v := 2^q/p+1
  have z := early j 0 (s+p) cut
  have c : cut<2^q := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by unfold q block;omega))
  have u : s+p<2^q := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by unfold q block;omega))
  have a : 2^q<s+p*v ∧ s+p*v<2^q+2^q := by
    have := Nat.div_add_mod (2^q) p
    have := Nat.mod_lt (2^q) b
    unfold v
    rw [Nat.mul_succ]
    omega
  have k : (s+p*v)%7=5 := by rw [Nat.add_mod,Nat.mul_mod,h,g,Nat.zero_mul]
  have l : (s+p*v).log2=q := by
    obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt a.1)
    rw [e]
    exact logarithm (by omega)
  have y : q.log2=exponent j 0 (s+p) cut := logarithm (by omega)
  have e : axis (s+p*v)=j := by
    rw [axis,l,y,show q-2^exponent j 0 (s+p) cut=index j by unfold q block;omega,invert]
  exact ⟨v,by omega,k,e,by rw [Sync.site,if_neg (by omega),if_pos k,e]⟩

theorem period {x : Row} {a q : Nat} (h : spaced x a q) (b : 0<q) :
    ∃s p : Nat,0<p ∧ ∀t v : Nat,s≤t → ∀i : Nat,a≤i → row x (t+p*v) i=row x t i := by
  have u (i : Int) (l : (a:Int)-1<i) : x (i+↑q)=x i := by
    have y := h i.toNat (by omega)
    rwa [show (↑(i.toNat+q:Nat):Int)=i+↑q by omega,show (↑i.toNat:Int)=i by omega] at y
  obtain ⟨s,p,k,_,y⟩ := Cascade.periodic_tail_repeat x ((a:Int)-1) q b u
  have r (i : Int) (l : (a:Int)≤i) : Ruler.frame x (s+p) i=Ruler.frame x s i := by
    have d := y (a-1-i) (by omega)
    unfold Cascade.frame at d
    rwa [show (a:Int)-1+↑(s+p:Nat)-(a-1-i)=i+↑(s+p:Nat) by omega,
      show (a:Int)-1+↑s-(a-1-i)=i+↑s by omega] at d
  refine ⟨s,p,k,?_⟩
  intro t v l i e
  induction v with
  | zero => rw [Nat.mul_zero,Nat.add_zero]
  | succ v ih =>
    apply Eq.trans _ ih
    obtain ⟨m,d⟩ := Nat.exists_eq_add_of_le (show s≤t+p*v by omega)
    unfold row
    rw [Nat.mul_succ,←Nat.add_assoc,d,show s+m+p=s+p+m by omega,Ruler.add x (s+p),Ruler.add x s m]
    exact Ruler.same r m (↑i:Int) (by omega)

theorem distinct {x y : Row} {a q m : Nat} (h : spaced y a q) (g : varied y a)
    (p : q%3=1) (l : ∀i : Int, (m:Int)≤i → x i=false) (cut : Nat) :
    ∃t,cut<t ∧ t%7=5 ∧ (a:Int)≤axis t ∧ Sync.trace y t=true ∧ Sync.trace x t=false := by
  obtain ⟨s,r,b,z⟩ := period h (by omega)
  obtain ⟨j,u,e,d⟩ := bright h p g (7*s+5) m
  obtain ⟨v,c,o,rj,w⟩ := dwell j (7*s+5) (7*r) cut (by omega) (by omega) (by omega)
  let t := 7*s+5+7*r*v
  have k : row y t j=true := by
    unfold t
    rw [show 7*r*v=r*(7*v) by rw [Nat.mul_comm 7 r,Nat.mul_assoc],z _ _ (by omega) _ u,d]
  refine ⟨t,c,o,by rw [rj];omega,?_,?_⟩
  · rw [Sync.trace,w]
    exact k
  rw [Sync.trace,w,isolated _ _ _ (by intro i b _;exact l i (by omega))]
  exact l _ (by omega)

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Ring
