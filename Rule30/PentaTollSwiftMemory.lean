import Rule30.PentaTollSwiftPeriod
import Rule30.PentaTollEyeLatchTrail
import Rule30.Cascade
import Rule30.Plan.Packed

/-! Eastern information needed across a long stretch of silent
cycles. Two snapshots of the SAME orbit can agree through any
prescribed eastern distance yet lead to different open pickups. -/
namespace Rule30.Penta.Toll.Swift
open Plan.Packed (pack pack_bit pack_lt)
open EyeLatch (Trail)
set_option Elab.async false
variable {p : Program} {d : Nat} {x : Row}

def scene (x : Row) (j : Nat) := run x (length*j)

theorem Repeats.again (r : Repeats p d) (j i : Nat) : p (j+d*i)=p j := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.mul_succ,←Nat.add_assoc,r.2,ih]

theorem Repeats.tape (r : Repeats p d) (j i : Nat) : supply p (j+d*i)=supply p j := by
  have h (n t : Nat) : build p (t+d*i) n=build p t n := by
    induction n generalizing t with
    | zero => rfl
    | succ n ih => rw [build,build,r.again,show t+d*i+1=t+1+d*i by omega,ih]
  funext z
  rw [supply,supply,h]

theorem unchanged (p : Program) (u : Nat → Bool) (j i : Nat)
    (h : ∀k,k<i → u (j+k)=false) : carry p u (j+i)=carry p u j := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [←Nat.add_assoc,carry,h i (by omega),Rule.next,ih (fun _ l => h _ (by omega))]
    simp

theorem Repeats.paused (r : Repeats p d) (e : Fits x p) {j m : Nat}
    (silence : ∀k,k<m → receive p x (j+k)=false)
    (i k : Nat) (l : d*i+k<m) :
    Ready (scene x (j+d*i+k)) p (j+k) (carry p (receive p x) j,false) := by
  have a := e.live (j+d*i+k)
  have b : pair x p (j+d*i+k)=(carry p (receive p x) j,false) := by
    rw [pair,Nat.add_assoc,silence _ l,unchanged _ _ _ _ (fun _ z => silence _ (by omega))]
  rw [Ready,b,show j+d*i+k=j+k+d*i by omega,r.tape] at a
  rw [scene,show j+d*i+k=j+k+d*i by omega]
  exact a

theorem firstHigh {u : Nat → Bool} {j : Nat} (i : Nat) (l : j≤i) (h : u i=true) :
    ∃a,j≤a ∧ u a=true ∧ ∀k,j≤k → k<a → u k=false := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases q : ∃k,j≤k ∧ k<i ∧ u k=true
    · obtain ⟨k,v,w,f⟩ := q
      exact ih _ w v f
    exact ⟨i,l,h,fun k v w => Bool.eq_false_iff.mpr (fun f => q ⟨k,v,w,f⟩)⟩

theorem ending (u : Nat → Bool) (live : ∀t,∃i,t≤i ∧ u i=true)
    (gaps : ∀t n,∃j,t≤j ∧ ∀i,i<n → u (j+i)=false) (t n : Nat) :
    ∃j,t≤j ∧ u (j+n)=true ∧ ∀i,i<n → u (j+i)=false := by
  obtain ⟨j,b,s⟩ := gaps t n
  obtain ⟨i,l,h⟩ := live j
  obtain ⟨a,v,w,g⟩ := firstHigh i l h
  have z : j+n≤a := by
    apply Nat.le_of_not_gt
    intro f
    have y := s (a-j) (by omega)
    rw [Nat.add_sub_of_le v,w] at y
    contradiction
  exact ⟨a-n,by omega,by rw [Nat.sub_add_cancel (by omega),w],fun k f => g _ (by omega) (by omega)⟩

theorem view (x : Row) (j n : Nat) (l : 0<n) :
    contacts x (j+n)=run (scene x j) (length*n-344) 220 := by
  rw [timestamp _ _ (by omega),scene,←run_add,Nat.mul_add,
    Nat.add_sub_assoc (by unfold length;omega)]

/-- Both samples are on ordinary Rule 30. They use identical programs
and have identical packets until the eastern bit breaks the tie.
The lower bound w applies both to the delay in slots and the width
of the common eastern prefix. -/
structure Contrast (x : Row) (p : Program) (d w a b n : Nat) : Prop where
  separation : a<b ∧ b≤a+d*2^w
  delay : w<n ∧ n≤d*2^w+w+1
  programs : ∀k,p (a+k)=p (b+k)
  agree : ∀i : Int,i<8+↑w → scene x a i=scene x b i
  quiet : ∀k,k<n → receive p x (a+k)=false ∧ receive p x (b+k)=false ∧
    ∀i : Int,i<8 → scene x (a+k) i=scene x (b+k) i
  openAt : (p (a+n-1)).admit=true ∧ (p (b+n-1)).admit=true
  low : run (scene x a) (length*n-344) 220=false
  high : run (scene x b) (length*n-344) 220=true
  source : ∃z : Int,8+↑w≤z ∧ z≤220+↑(length*n-344) ∧ scene x a z≠scene x b z ∧
    Trail (scene x a) (scene x b) z (length*n-344) 220

def Remote (x : Row) (p : Program) (d : Nat) :=
  ∀t w,∃a b n,t≤a ∧ Contrast x p d w a b n

theorem remote (r : Repeats p d) (e : Fits x p)
    (live : ∀t,∃i,t≤i ∧ receive p x i=true)
    (gaps : ∀t n,∃j,t≤j ∧ ∀i,i<n → receive p x (j+i)=false) : Remote x p d := by
  intro t w
  let m := d*2^w+w+1
  obtain ⟨j,l,h,g⟩ := ending _ live gaps t m
  let bit (i k : Nat) := scene x (j+d*i) (8+↑k)
  obtain ⟨i,k,lt,le,s⟩ := Cascade.duplicate (2^w) (fun i => pack (bit i) w) (fun i => pack_lt _ _)
  have u := Nat.mul_lt_mul_of_pos_left lt r.1
  have v := Nat.mul_le_mul_left d le
  let a := j+d*i
  let b := j+d*k
  let n := m-d*k
  have r1 : w<n := by unfold n m;omega
  have r2 : d*k+n=m := by unfold n m;omega
  have same (q : Nat) : p (a+q)=p (b+q) := by
    rw [show a+q=j+q+d*i by unfold a;omega,show b+q=j+q+d*k by unfold b;omega,r.again,r.again]
  have quiet (q : Nat) (z : q<n) :
      receive p x (a+q)=false ∧ receive p x (b+q)=false ∧
        ∀y : Int,y<8 → scene x (a+q) y=scene x (b+q) y := by
    refine ⟨?_,?_,EyeLatch.agreement (r.paused e g i q (by omega)) (r.paused e g k q (by omega))⟩
    · rw [show a+q=j+(d*i+q) by unfold a;omega,g _ (by omega)]
    rw [show b+q=j+(d*k+q) by unfold b;omega,g _ (by omega)]
  have common (y : Int) (z : y<8+↑w) : scene x a y=scene x b y := by
    by_cases f : y<8
    · exact (quiet 0 (by omega)).2.2 _ f
    have v := congrArg (fun g : Nat => g.testBit (y-8).toNat) s
    simp only [pack_bit,decide_eq_true (by omega : (y-8).toNat<w),Bool.true_and,bit,
      show (8:Int)+↑(y-8).toNat=y by omega] at v
    exact v
  have hb : receive p x (b+n)=true := by rw [show b+n=j+m by unfold b;omega,h]
  rw [receive,Bool.and_eq_true,view _ _ _ (by omega)] at hb
  have openA : (p (a+n-1)).admit=true := by
    rw [show a+n-1=a+(n-1) by omega,same,show b+(n-1)=b+n-1 by omega,hb.1]
  have ha : receive p x (a+n)=false := by
    rw [show a+n=j+(d*i+n) by unfold a;omega,g _ (by omega)]
  rw [receive,openA,Bool.true_and,view _ _ _ (by omega)] at ha
  refine ⟨a,b,n,by unfold a;omega,⟨⟨by unfold a b;omega,by unfold a b;omega⟩,
    ⟨r1,by unfold n m;omega⟩,same,common,quiet,⟨openA,hb.1⟩,ha,hb.2,?_⟩⟩
  obtain ⟨z,diff,path⟩ := EyeLatch.follows (show run (scene x a) (length*n-344) 220≠
    run (scene x b) (length*n-344) 220 by rw [ha,hb.2];decide)
  have := EyeLatch.bounds path
  exact ⟨z,Int.le_of_not_gt (fun f => diff (common _ f)),by omega,diff,path⟩

end Rule30.Penta.Toll.Swift
