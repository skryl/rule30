import Rule30.PentaTollSwiftMemory
import Rule30.PentaTollSwiftLoad
import Rule30.PentaTollEyeTrace

/-! Under the timing-free FIFO condition, the growing instance
already requires arbitrarily distant information in the eastern
half. This statement makes no assumption about the copy dates. -/
namespace Rule30.Penta.Toll.Swift
open Eye (Aperiodic growing stage)
open EyeLatch (Trail)
open Station (machine template)
open Plan.Packed (pack pack_bit pack_lt)
set_option Elab.async false
variable {p : Program} {d : Nat} {x : Row}

theorem changes {Q : Type} (u : Station.Driver Q) (e : Fits x (sender u).program)
    (o : ((sender u).flow x).Ordered) (growth : Eye.Grows u) :
    Aperiodic (receive (sender u).program x) := by
  let v := sender u
  intro t m h
  obtain ⟨k,l,f⟩ := growth (t+4*(m*u.c.size))
  obtain ⟨j,n,b,a,_⟩ := o.load (v.consistent e) k
  let s := iterateSource (Two.step u.p) u.s k
  change t+4*(m*u.c.size)≤s.x at f
  change Eye.record u.label (receive v.program x) j n=Triad.beginAt s at a
  have len := Eye.capacity u.label (receive v.program x) j n
  rw [a] at len
  have := Nat.le_trans (Nat.le_add_right _ _) (Eye.massBound s)
  have := Nat.lt_two_pow_self (n:=s.x)
  obtain ⟨i,r,_,c⟩ := Eye.variation u a h (by omega)
  exact ⟨i,by omega,c⟩

theorem growingChanges (e : Fits x (sender template).program) (g : FIFO growing (stage 0) x) :
    Aperiodic (receive (sender template).program x) := by
  rw [←commonProgram growing (stage 0)] at e ⊢
  exact changes (machine growing (stage 0)) e ((order_iff growing (stage 0) x).mpr g) Eye.interpreterGrows

/-- An arbitrarily long common history ends at a genuine physical
pickup disagreement. Earlier admitted inputs can be high or low. -/
structure Divergence (x : Row) (p : Program) (w a b n : Nat) : Prop where
  positive : 0<n
  programs : ∀k,p (a+k)=p (b+k)
  agree : ∀i : Int,i<8+↑w → scene x a i=scene x b i
  prior : ∀k,k<n → ∀i : Int,i<8 → scene x (a+k) i=scene x (b+k) i
  openAt : (p (a+n-1)).admit=true ∧ (p (b+n-1)).admit=true
  differs : run (scene x a) (length*n-344) 220≠run (scene x b) (length*n-344) 220
  source : ∃z : Int,8+↑w≤z ∧ z≤220+↑(length*n-344) ∧ scene x a z≠scene x b z ∧
    Trail (scene x a) (scene x b) z (length*n-344) 220

theorem Contrast.divergence {d w a b n : Nat} (g : Contrast x p d w a b n) :
    Divergence x p w a b n :=
  ⟨Nat.zero_lt_of_lt g.delay.1,g.programs,g.agree,fun k l => (g.quiet k l).2.2,
    g.openAt,by rw [g.low,g.high];decide,g.source⟩

theorem splitTime {v : Nat → Bool} (h : Aperiodic v) {a b : Nat}
    (l : a<b) (s : v a=v b) :
    ∃n,0<n ∧ v (a+n)≠v (b+n) ∧ ∀k,k<n → v (a+k)=v (b+k) := by
  have first (n : Nat) (d : v (a+n)≠v (b+n)) :
      ∃i,0<i ∧ v (a+i)≠v (b+i) ∧ ∀k,k<i → v (a+k)=v (b+k) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases q : ∃k,k<n ∧ v (a+k)≠v (b+k)
      · obtain ⟨k,b,f⟩ := q
        exact ih _ b f
      exact ⟨n,Nat.pos_of_ne_zero (by rintro rfl;exact d s),d,
        fun k u => Decidable.byContradiction (fun f => q ⟨k,u,f⟩)⟩
  obtain ⟨j,r,z⟩ := h a (b-a) (by omega)
  apply first (j-a)
  rw [Nat.add_sub_of_le r,show b+(j-a)=j+(b-a) by omega]
  exact Ne.symm z

theorem far (r : Repeats p d) (e : Fits x p) (h : Aperiodic (receive p x)) (t w : Nat) :
    ∃a b n,t≤a ∧ a<b ∧ b≤a+d*2^(8+w) ∧ Divergence x p w a b n := by
  let bit (i k : Nat) := scene x (t+d*i) ↑k
  obtain ⟨i,j,l,b,s⟩ := Cascade.duplicate (2^(8+w)) (fun i => pack (bit i) (8+w))
    (fun i => pack_lt _ _)
  let u := t+d*i
  let v := t+d*j
  have a : u<v := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left l r.1) t
  have same (q : Nat) : p (u+q)=p (v+q) := by
    rw [show u+q=t+q+d*i by unfold u;omega,show v+q=t+q+d*j by unfold v;omega,r.again,r.again]
  have base (q : Nat) : supply p (u+q)=supply p (v+q) := by
    rw [show u+q=t+q+d*i by unfold u;omega,show v+q=t+q+d*j by unfold v;omega,r.tape,r.tape]
  have common (z : Int) (f : z<8+↑w) : scene x u z=scene x v z := by
    by_cases k : z<0
    · exact ((e.live u).base z k).trans ((congrFun (base 0) z).trans ((e.live v).base z k).symm)
    have c := congrArg (fun m : Nat => m.testBit z.toNat) s
    simp only [pack_bit,decide_eq_true (by omega : z.toNat<8+w),Bool.true_and,bit,
      show (↑z.toNat:Int)=z by omega] at c
    exact c
  have init : receive p x u=receive p x v := by
    rw [←(e.data u).1,←(e.data v).1]
    exact common 4 (by omega)
  obtain ⟨n,pos,diff,c⟩ := splitTime h a init
  have phase (q : Nat) (f : q≤n) :
      carry p (receive p x) (u+q)=carry p (receive p x) (v+q) := by
    induction q with
    | zero =>
      rw [Nat.add_zero,Nat.add_zero,←(e.data u).2,←(e.data v).2]
      exact common 5 (by omega)
    | succ q ih =>
      rw [←Nat.add_assoc,←Nat.add_assoc,carry,carry,same,c q (by omega),ih (by omega)]
  have prior (q : Nat) (f : q<n) : ∀z : Int,z<8 → scene x (u+q) z=scene x (v+q) z := by
    have y := e.live (u+q)
    rw [Ready,base,pair,phase q (by omega),c q f] at y
    exact EyeLatch.agreement y (e.live (v+q))
  have card : p (u+n-1)=p (v+n-1) := by
    rw [show u+n-1=u+(n-1) by omega,same,show v+(n-1)=v+n-1 by omega]
  rw [receive,receive,card,view _ _ _ pos,view _ _ _ pos] at diff
  have enabled : (p (v+n-1)).admit=true := by
    cases z : (p (v+n-1)).admit
    · rw [z,Bool.false_and,Bool.false_and] at diff;exact False.elim (diff rfl)
    rfl
  rw [enabled,Bool.true_and,Bool.true_and] at diff
  have cap := Nat.mul_le_mul_left d b
  refine ⟨u,v,n,by unfold u;omega,a,by unfold u v;omega,
    ⟨pos,same,common,prior,⟨by rw [card,enabled],enabled⟩,diff,?_⟩⟩
  obtain ⟨z,k,path⟩ := EyeLatch.follows diff
  have := EyeLatch.bounds path
  exact ⟨z,Int.le_of_not_gt (fun f => k (common _ f)),by omega,k,path⟩

theorem growingMemory (e : Fits x (sender template).program) (g : FIFO growing (stage 0) x)
    (t w : Nat) :
    ∃a b n,t≤a ∧ a<b ∧ b≤a+template.c.size*2^(8+w) ∧
      Divergence x (sender template).program w a b n :=
  far (periodic template) e (growingChanges e g) t w

end Rule30.Penta.Toll.Swift
