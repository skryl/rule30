import Rule30.RingContinue

/-!
Any finite list of programs, in order, occurs on one finite starting
row. Later insertions preserve the full evolution on earlier rays.
All their operations and the subsequent unbounded growth use that
same row. The list and all operands are fixed before tick zero.
-/
namespace Rule30.RingScan

structure Job where
  width : Nat
  code : Code

def Done (x : Tape) (w : Job) (a b : Nat) : Prop :=
  ∃ t u j h : Nat,a<t ∧ t<u ∧ u<b ∧ a<j ∧ 2≤h ∧
  ∀ k<w.width,let i := j+h*k
    i+1<b ∧ atTime x t i=(w.code k).left ∧ atTime x t (i+1)=(w.code k).right ∧
    atTime x u i=(!(w.code k).left) ∧ atTime x u (i+1)=fold w.code (k+1)

def Log (x : Tape) : List Job → Nat → Prop
  | [],_ => True
  | w::ws,b => ∃ a,a≤b ∧ Log x ws a ∧ Done x w a b

variable {x y : Tape} {a b : Nat} {w : Job} {ws : List Job}

theorem retain (e : ∀ i<b,x i=y i) (t i : Nat) (h : i<b) : atTime x t i=atTime y t i := by
  rw [run_eq,run_eq]
  exact local_steps _ _ (fun _ _ _ => e _ (by omega))

theorem Done.retain (v : Done x w a b) (e : ∀ i<b,x i=y i) : Done y w a b := by
  obtain ⟨t,u,j,h,p,q,r,s,z,f⟩ := v
  refine ⟨t,u,j,h,p,q,r,s,z,?_⟩
  intro k l
  have d := f k l
  dsimp only at d ⊢
  have g := d.1
  rw [← RingScan.retain e t _ (by omega),← RingScan.retain e t _ g,
      ← RingScan.retain e u _ (by omega),← RingScan.retain e u _ g]
  exact d

theorem Log.retain (v : Log x ws b) (e : ∀ i<b,x i=y i) : Log y ws b := by
  induction ws generalizing b with
  | nil => trivial
  | cons w ws ih =>
    obtain ⟨a,h,c,d⟩ := v
    exact ⟨a,h,ih c (fun _ h => e _ (by omega)),d.retain e⟩

namespace Setup
variable (g : Setup)

theorem clock (n : Nat) : n≤g.tick n := by
  induction n with
  | zero => omega
  | succ n ih => have := g.order n;omega

theorem insert (w : Job) (a : Nat) :
    ∃ f : Setup, ∃ b, f.start=g.start ∧ a≤b ∧
    (∀ i<a,g.input i=f.input i) ∧ Done f.input w a b := by
  obtain ⟨n,d,h,u,v⟩ := g.arbitrary (a+w.width+1)
  have m : w.width≤n := by omega
  have p : w.width≤g.src.size n := by omega
  obtain ⟨j,lo,hi,t,r⟩ := g.physical d h m p
  obtain ⟨f,eq,e⟩ := g.resume n j w.code w.width
  have b := g.clock n
  have z := g.order n
  have q := sufficient g.src (n+1)
  let s := 2*g.src.size n*g.strideAt n
  have l : 0<g.strideAt n := Nat.succ_pos _
  have g₁ := (ring g.src n).least.1
  have ls : 2≤s := Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ l)
  refine ⟨f,g.tick (n+1)+j+s*w.width+2,e,by omega,?_,?_⟩
  · intro i l
    rw [eq]
    symm
    apply g.support d t lo
    intro k _
    left
    unfold place spot loc
    omega
  refine ⟨_,_,j,s,?_,z,by omega,by omega,ls,?_⟩
  · omega
  intro k hk
  have y := r w.code k hk
  have o : g.place n j k=j+s*k := by
    unfold place spot loc s
    rw [Nat.mul_comm k,← Nat.mul_assoc]
  have c := Nat.mul_le_mul_left s (Nat.le_of_lt hk)
  dsimp only at y ⊢
  rw [o] at y
  rw [eq]
  exact ⟨by omega,y⟩

theorem assemble (ws : List Job) :
    ∃ f : Setup, f.start=g.start ∧ ∃ b, Log f.input ws b := by
  induction ws with
  | nil => exact ⟨g,rfl,0,trivial⟩
  | cons w ws ih =>
    obtain ⟨f,h,a,z⟩ := ih
    obtain ⟨f',b,e,l,v,d⟩ := f.insert w a
    exact ⟨f',e.trans h,b,a,l,z.retain v,d⟩

end Setup

theorem series (ws : List Job) :
    ∃ f : Setup, f.start=0 ∧ (∀ i≥f.src.cut,f.input i=false) ∧
      (∃ b,Log f.input ws.reverse b) ∧
      ∀ k, Seen (f.view (f.src.stage k)) (f.src.edge (f.src.stage k)) (3*2^k) := by
  obtain ⟨f,e,b,l⟩ := lone.assemble ws.reverse
  have a : f.start=0 := e
  have v := f.init
  rw [a,passes] at v
  exact ⟨f,a,fun i h => (congrFun v i).trans (f.src.quiet _ h),⟨b,l⟩,
    fun k => (f.stages k).1⟩

end Rule30.RingScan
