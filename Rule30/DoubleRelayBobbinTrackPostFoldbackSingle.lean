import Rule30.DoubleRelayBobbinTrackPostFoldbackPair

/-! A western period pulls back by at most a factor two in a single
step as soon as the periodic word contains a zero. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Foldback
open HiddenTile.Birch (Exterior)
open Seam (whole back scale)
set_option Elab.async false
set_option maxHeartbeats 950000
set_option maxRecDepth 1800

def Live (x : Row) := ∀ b : Bool, ∀ r : Int, ∃j<r,x j=b
def Tail (x : Row) (p : Nat) := ∃a,Exterior x a p
def Flat (x : Row) (a : Nat) (b : Bool) := ∀j< -(a:Int),x j=b

variable {x : Row} {a p q : Nat} {j : Int}

theorem enlarge (h : Exterior x a p) {b : Nat} (l : a≤b) : Exterior x b p :=
  back fun i r => whole h i (by omega)

theorem trim (h : Exterior x a q) (l : 0<q) (z : Tail x p) : Exterior x a p := by
  obtain ⟨b,g⟩ := z
  have m := scale h b
  have w := Nat.mul_le_mul_right b l
  rw [Nat.one_mul] at w
  apply back
  intro i u
  rw [←whole m (i-↑p) (by omega),←whole m i (by omega),
    show i-↑p-↑(q*b:Nat)=i-↑(q*b:Nat)-↑p by omega,whole g _ (by omega)]

theorem solid (h : Exterior x a p) (l : 0<p) (b : Bool)
    (s : ∀i, -↑(a+p:Nat)≤i → i< -↑a → x i=b) : Flat x a b := by
  intro i r
  let d := (-↑a-1-i).toNat
  have z := Nat.mod_add_div d p
  have v := Nat.mod_lt d l
  have e : i= -↑a-1-↑(d%p:Nat)-↑(p*(d/p):Nat) := by unfold d at *;omega
  rw [e,whole (scale h (d/p)) _ (by omega)]
  exact s _ (by omega) (by omega)

theorem bounded_zero (h : Exterior x a p) (l : 0<p) (g : Live x) :
    ∃j,-↑(a+p:Nat)≤j ∧ j< -↑a ∧ x j=false := by
  apply Classical.byContradiction
  intro r
  have s : Flat x a true := solid h l _ (by
    intro i u v
    cases e : x i
    · exact False.elim (r ⟨i,u,v,e⟩)
    rfl)
  obtain ⟨i,u,v⟩ := g false (-↑a)
  exact Bool.noConfusion (v.symm.trans (s _ u))

theorem splitLive (h : Exterior x a p) (l : 0<p) : Live x ∨ ∃b,Flat x a b := by
  by_cases g : Live x
  · exact Or.inl g
  right
  apply Classical.byContradiction
  intro r
  apply g
  intro b v
  apply Classical.byContradiction
  intro s
  have f := scale h ((-v).toNat+1)
  have w := Nat.mul_le_mul_right ((-v).toNat+1) l
  rw [Nat.one_mul] at w
  refine r ⟨!b,solid h l _ ?_⟩
  intro i _ e
  have u : x (i-↑(p*((-v).toNat+1):Nat))≠b := fun d => s ⟨_,by omega,d⟩
  rw [whole f _ (by omega)] at u
  cases b <;> cases z : x i <;> simp_all

theorem previousLive (g : Live (Rule30.step x)) : Live x := by
  intro b r
  obtain ⟨i,u,v⟩ := g true (r-1)
  apply Classical.byContradiction
  intro z
  have k (j : Int) (l : j<r) : x j= !b := by
    have d : x j≠b := fun s => z ⟨j,l,s⟩
    cases b <;> cases e : x j <;> simp_all
  rw [Rule30.step,localRule,k _ (by omega),k _ (by omega),k _ (by omega)] at v
  cases b <;> contradiction

theorem persist (h : Exterior (Rule30.step x) a p) (l : j< -↑a)
    (e : cell x (j-↑p)=cell x j) (i : Int) (r : i≤j) : x (i-↑p)=x i := by
  have f (n : Nat) : cell x (j-↑n-↑p)=cell x (j-↑n) := by
    induction n with
    | zero => simpa using e
    | succ n ih =>
      rw [show j-↑(n+1:Nat)-↑p=j-↑n-↑p-1 by omega,
        show j-↑(n+1:Nat)=j-↑n-1 by omega,earlier,earlier,whole h _ (by omega),ih]
  have z := f (j-i).toNat
  rw [show j-↑(j-i).toNat=i by omega] at z
  exact congrArg Prod.fst z

theorem distinctCells (h : Exterior (Rule30.step x) a p) (g : ¬Tail x p)
    (l : j< -↑a) : cell x (j-↑p)≠cell x j := by
  intro e
  exact g ⟨(-j).toNat,back fun i u => persist h l e i (by omega)⟩

private theorem three (b : Bool) (u v w : Pair) :
    prev b (prev false u)=prev b (prev false v) ∨
    prev b (prev false v)=prev b (prev false w) ∨
    prev b (prev false u)=prev b (prev false w) := by
  obtain ⟨e,f⟩ := u
  obtain ⟨g,h⟩ := v
  obtain ⟨i,j⟩ := w
  revert b e f g h i j
  decide +kernel

theorem single (h : Exterior (Rule30.step x) a p) (l : 0<p) (g : Live (Rule30.step x)) :
    Exterior x (a+3*p+2) (2*p) := by
  obtain ⟨i,u,v,b⟩ := bounded_zero h l g
  have h2 : Exterior (Rule30.step x) a (2*p) := by rw [Nat.mul_comm];exact scale h _
  let y := Rule30.step x
  have f (d : Nat) (h' : Exterior (Rule30.step x) a d) :
      cell x (i-2-↑d)=prev (y (i-1)) (prev false (cell x (i-↑d))) := by
    rw [show i-2-↑d=i-↑d-1-1 by omega,earlier,earlier,
      show i-↑d-1=i-1-↑d by omega,whole h' _ (by omega),whole h' _ (by omega),b]
  have q := three (y (i-1)) (cell x i) (cell x (i-↑p)) (cell x (i-↑(2*p:Nat)))
  have z : cell x (i-2)=prev (y (i-1)) (prev false (cell x i)) := by
    rw [show i-2=i-1-1 by omega,earlier,earlier,b]
  rw [←z,←f p h,←f _ h2] at q
  apply back
  intro j r
  rcases q with q|q|q
  · rw [show j-↑(2*p:Nat)=j-↑p-↑p by omega,
      persist h (by omega) q.symm _ (by omega),persist h (by omega) q.symm _ (by omega)]
  · rw [show i-2-↑(2*p:Nat)=i-2-↑p-↑p by omega] at q
    rw [show j-↑(2*p:Nat)=j-↑p-↑p by omega,
      persist h (by omega) q.symm _ (by omega),persist h (by omega) q.symm _ (by omega)]
  exact persist h2 (by omega) q.symm _ (by omega)

end Rule30.DoubleRelay.Bobbin.Track.Post.Foldback
