import Rule30.DoublePortResidue

/-!
An exact coordinate system for arbitrary finite precision. With
A and B initially zero, the elapsed time supplies the phase and B.
An independently chosen initial C supplies the remaining digit word.
No search through the 64·2^k possible commands is needed.
-/
namespace Rule30.Double.Depth
open Mask (Table atTime)

def width (k : Nat) := 4*2^k

theorem positive (k : Nat) : 0<(width k : Int) := by
  unfold width
  have := Nat.two_pow_pos k
  omega

/-- Geometric series 1 + 16 + ... + 16^k. Its product with −15
is 1 modulo the requested power of two. -/
def inverse15 : Nat → Int
  | 0 => 1
  | k+1 => 16*inverse15 k+1

theorem inverse15_spec (k : Nat) :
    ∃ z : Int, 15*inverse15 k+1=↑(width k)*z := by
  induction k with
  | zero => exact ⟨4,rfl⟩
  | succ k ih =>
    obtain ⟨z,h⟩ := ih
    refine ⟨8*z,?_⟩
    have e : (width (k+1):Int)=2*↑(width k) := by
      unfold width
      rw [Nat.pow_succ]
      omega
    rw [inverse15,e,Int.mul_assoc,Int.mul_left_comm (↑(width k)) 8]
    omega

private theorem reduce_mul (a b w : Int) : (a*(b%w))%w=(a*b)%w := by
  rw [Int.mul_emod a b w,Int.mul_emod a (b%w),Int.emod_emod]

private theorem combine (k : Nat) (v : Int) :
    (-15*(inverse15 k*v))%↑(width k)=v%↑(width k) := by
  obtain ⟨z,h⟩ := inverse15_spec k
  have e : -15*inverse15 k=1-↑(width k)*z := by omega
  rw [← Int.mul_assoc,e,Int.sub_mul,Int.one_mul,Int.sub_eq_add_neg,Int.mul_assoc,
    ← Int.mul_neg,Int.add_mul_emod_self_left]

def phase (a : Fin 16) := (16-a.val)%16

private theorem phase_at (m : Table) (n : Nat) :
    phase (atTime m (start 0) n).a=n%16 := by
  induction n with
  | zero => rw [Int.natCast_zero,Mask.atTime_zero];rfl
  | succ n ih =>
    rw [Int.natCast_succ,Mask.atTime_succ]
    change phase (State.down (atTime m (start 0) n).a)=_
    unfold phase State.down at *
    dsimp only
    omega

private theorem spin (m : Table) (n q : Nat) :
    let u := atTime m (start 0) n
    let v := atTime m (start 0) (↑n+16*q)
    v.a=u.a ∧ v.b=u.b-15*q := by
  dsimp only
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show ↑n+16*(↑(q+1:Nat):Int)=↑n+16*↑q+↑(16:Nat) by omega,
      ← Mask.atTime_add,Mask.atTime_nat]
    obtain ⟨a,b⟩ := Mask.step16 m (atTime m (start 0) (↑n+16*q))
    exact ⟨a.trans ih.1,by omega⟩

def turns (m : Table) (k : Nat) (s : State) :=
  (inverse15 k*(s.b-(atTime m (start 0) (phase s.a)).b)%↑(width k)).toNat

def age (m : Table) (k : Nat) (s : State) := phase s.a+16*turns m k s

def initialC (m : Table) (k : Nat) (s : State) :=
  ((s.c-(atTime m (start 0) (age m k s)).c)%↑(width k)).toNat

theorem turn_spec (m : Table) (k : Nat) (s : State) :
    ↑(turns m k s)=inverse15 k*(s.b-(atTime m (start 0) (phase s.a)).b)%↑(width k) := by
  rw [turns,Int.toNat_of_nonneg (Int.emod_nonneg _ (show (width k:Int)≠0 by have := positive k;omega))]

theorem initialC_spec (m : Table) (k : Nat) (s : State) :
    ↑(initialC m k s)=(s.c-(atTime m (start 0) (age m k s)).c)%↑(width k) := by
  rw [initialC,Int.toNat_of_nonneg (Int.emod_nonneg _ (show (width k:Int)≠0 by have := positive k;omega))]

theorem range (m : Table) (k : Nat) (s : State) :
    initialC m k s < 4*2^k ∧ age m k s < 64*2^k := by
  have g : (initialC m k s:Int)<↑(width k) := by
    rw [initialC_spec];exact Int.emod_lt_of_pos _ (positive k)
  have b : (turns m k s:Int)<↑(width k) := by
    rw [turn_spec];exact Int.emod_lt_of_pos _ (positive k)
  unfold width at g b
  unfold age phase
  omega

theorem start_shift (m : Table) (c : Nat) (n : Int) :
    atTime m (start c) n=(atTime m (start 0) n).shift 0 c := by
  rw [← Mask.atTime_shift]
  simp [State.shift,start]

theorem coordinates (m : Table) (k : Nat) (s : State) :
    residue k (atTime m (start (initialC m k s)) (age m k s))=residue k s := by
  have a := phase_at m (phase s.a)
  have p : (atTime m (start 0) (phase s.a)).a=s.a := by
    apply Fin.ext
    unfold phase at *
    omega
  obtain ⟨x,y⟩ := spin m (phase s.a) (turns m k s)
  have j : (age m k s:Int)=↑(phase s.a)+16*↑(turns m k s) := by unfold age;omega
  rw [← j] at x y
  rw [start_shift,residue,residue,State.shift]
  dsimp only
  congr 1
  · exact x.trans p
  · let u := (atTime m (start 0) (phase s.a)).b
    change (_+2*0)%↑(width k)=s.b%↑(width k)
    rw [y,Int.mul_zero,Int.add_zero,turn_spec]
    change (u-15*(inverse15 k*(s.b-u)%↑(width k)))%↑(width k)=_
    rw [Int.sub_eq_add_neg,← Int.neg_mul,Int.add_emod,reduce_mul,combine,
      ← Int.add_emod,show u+(s.b-u)=s.b by omega]
  · change (_+↑(initialC m k s))%↑(width k)=s.c%↑(width k)
    rw [initialC_spec,Int.add_emod_emod]
    congr 1
    omega

theorem reaches (m : Table) (k : Nat) (s : State) :
    ∃ c n : Nat, c < 4*2^k ∧ n < 64*2^k ∧ residue k (atTime m (start c) n)=residue k s :=
  ⟨initialC m k s,age m k s,(range m k s).1,(range m k s).2,coordinates m k s⟩

/-- Invert the encoding on its canonical rectangle. Equal residues
already determine both the initial word and the command index. -/
theorem unique (m : Table) (k : Nat) (s : State) {c n : Nat}
    (hc : c<4*2^k) (hn : n<64*2^k)
    (e : residue k (atTime m (start c) n)=residue k s) :
    c=initialC m k s ∧ n=age m k s := by
  rw [start_shift] at e
  have p : phase s.a=n%16 := by
    rw [← phase_at m n]
    exact congrArg phase (congrArg State.a e).symm
  have h : (n:Int)=↑(phase s.a)+16*↑(n/16:Nat) := by omega
  have t : turns m k s=n/16 := by
    obtain ⟨_,b⟩ := spin m (phase s.a) (n/16)
    rw [← h] at b
    let u := (atTime m (start 0) (phase s.a)).b
    let w := (width k:Int)
    have d : (s.b-u)%w=(-15*↑(n/16:Nat))%w := by
      have z := congrArg State.b e.symm
      change s.b%w=((atTime m (start 0) n).b+2*0)%w at z
      rw [b,Int.mul_zero,Int.add_zero] at z
      change s.b%w=(u-15*↑(n/16:Nat))%w at z
      rw [Int.sub_emod,z,← Int.sub_emod,show u-15*↑(n/16:Nat)-u= -15*↑(n/16:Nat) by omega]
    apply Int.ofNat_inj.mp
    rw [turn_spec]
    change inverse15 k*(s.b-u)%w=_
    rw [← reduce_mul,d,reduce_mul,Int.mul_left_comm,combine,Int.emod_eq_of_lt (by omega)
      (by unfold width;omega)]
  have a : n=age m k s := by unfold age;omega
  have v := congrArg State.c e.symm
  change s.c%↑(width k)=((atTime m (start 0) n).c+↑c)%↑(width k) at v
  refine ⟨?_,a⟩
  apply Int.ofNat_inj.mp
  rw [initialC_spec,← a,Int.sub_emod,v,← Int.sub_emod,
    show (atTime m (start 0) ↑n).c+↑c-(atTime m (start 0) ↑n).c=↑c by omega,
    Int.emod_eq_of_lt (by omega) (by unfold width;omega)]

theorem canonical (m : Table) (k c n : Nat) (hc : c<4*2^k) (hn : n<64*2^k) :
    let s := residue k (atTime m (start c) n)
    initialC m k s=c ∧ age m k s=n := by
  have e : residue k (atTime m (start c) n)=residue k (residue k (atTime m (start c) n)) := by
    simp [residue,Int.emod_emod]
  have u := unique m k _ hc hn e
  exact ⟨u.1.symm,u.2.symm⟩

/-- The first return of the whole residue vector has this exact
period. No proper divisor gives even a single earlier return. -/
theorem first_return (m : Table) (k c n : Nat) (hc : c<4*2^k) (hn : n<64*2^k) :
    residue k (atTime m (start c) n)=residue k (start c) ↔ n=0 := by
  constructor
  · intro e
    have u := canonical m k c n hc hn
    have z := canonical m k c 0 hc (by omega)
    rw [e] at u
    rw [Int.natCast_zero,Mask.atTime_zero] at z
    exact u.2.symm.trans z.2
  rintro rfl
  simp

end Rule30.Double.Depth
