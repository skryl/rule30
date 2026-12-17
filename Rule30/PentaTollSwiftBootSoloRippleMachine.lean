import Rule30.PentaTollSwiftBootSoloRipplePair

/-! The source program increments Y, then decrements X and jumps
to the first instruction if X was positive. On zero it falls off
the table. The only physical condition is the finite ordered prefix
through the last pair of the halting pass. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse.Ripple
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000

def program : Two.CM.Table := [.incY,.decX 0]
def stage (a b : Nat) : Two.CM.State := ⟨0,a,b⟩
def source (a b : Nat) := iterateSource (Two.CM.next program) (stage a b)

theorem positive (a b : Nat) : source (a+1) b 2=stage a (b+1) := rfl

theorem cycles (a b n : Nat) (l : n≤a) : source a b (2*n)=stage (a-n) (b+n) := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    cases a with
    | zero => omega
    | succ a =>
      rw [source,show 2*(n+1)=2+2*n by omega,Two.Quotient.compose]
      change source a (b+1) (2*n)=_
      rw [ih _ _ (by omega),Nat.succ_sub_succ_eq_sub,show b+1+n=b+(n+1) by omega]

theorem halt (a b : Nat) :
    source a b (2*(a+1))=⟨2,0,b+a+1⟩ := by
  have g := cycles a b a (Nat.le_refl _)
  rw [source,Nat.sub_self] at g
  rw [source,Nat.mul_succ,Two.Quotient.compose,g]
  rfl

variable {x : Row} {y w : List Bool}

theorem track (h : Active x) (q : x 5=true) (a : y≠[]) (b : w≠[])
    (reserve : remaining w<remaining y) {n : Nat} (l : n≤remaining w)
    (v : Valid x (pair y w) (span y w*n)) :
    ∃y' w',pending x (pair y w) (span y w*n)=pair y' w' ∧
      source (remaining w) (value y) (2*n)=stage (remaining w') (value y') := by
  induction n generalizing x y w with
  | zero => exact ⟨y,w,rfl,rfl⟩
  | succ n ih =>
    let d := span y w
    have m : span y w*(n+1)=d+d*n := by unfold d;rw [Nat.mul_succ];omega
    rw [m] at v ⊢
    obtain ⟨_,u,c⟩ := compose x (pair y w) d (d*n)
    obtain ⟨s,t⟩ := c.mp v
    obtain ⟨e,z,p,_⟩ := round h q a b s
    have f := (debit w (by omega)).2
    have g := (debit y (by omega)).2
    have d' : span (add true y) (add true w)=d := sameWidth reserve (by omega)
    have vt : Valid (state x d) (pair (add true y) (add true w))
        (span (add true y) (add true w)*n) := by rw [d'];rw [p] at t;exact t
    obtain ⟨y',w',r,k⟩ := ih e z (stays _ a) (stays _ b) (by omega) (by omega) vt
    rw [d'] at r
    refine ⟨y',w',?_,?_⟩
    · rw [u,p,r]
    rw [cycles _ _ _ (by omega),correct,Bool.toNat_true] at k
    rw [cycles _ _ _ l,show remaining w-(n+1)=remaining (add true w)-n by omega,
      show value y+(n+1)=value y+1+n by omega]
    exact k

def cost (y w : List Bool) := span y w*(remaining w+1)

theorem signal (h : Active x) (q : x 5=true) (a : y≠[]) (b : w≠[])
    (reserve : remaining w<remaining y) (v : Valid x (pair y w) (cost y w)) :
    let d := cost y w
    source (remaining w) (value y) (2*(remaining w+1))=⟨2,0,value y+remaining w+1⟩ ∧
      run x (139074*(d-1)+69541) 3=true ∧
      ∀j,j<d-1 → run x (139074*j+69541) 3=false := by
  have g := last h q a b reserve v
  have p : 0<cost y w := by
    apply Nat.mul_pos _ (Nat.succ_pos _)
    have : 0<w.length := by cases w <;> simp_all only [ne_eq,not_true_eq_false,List.length_cons,Nat.succ_pos]
    unfold span
    omega
  change ∀i,i<cost y w → _ at g
  refine ⟨halt _ _,?_,?_⟩
  · rw [←when]
    exact (g _ (by omega)).mpr (by unfold cost at *;omega)
  intro i l
  rw [←when]
  apply Bool.eq_false_iff.mpr
  intro r
  have e := (g i (by omega)).mp r
  unfold cost at *
  omega

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse.Ripple
