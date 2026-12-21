import Rule30.BobbinLogicTailPrimeEpochForkSites

/-!
A period certificate without a long forward replay. A column that
goes high once in the period synchronizes the next one. Hence if
every intervening column has a high, one more column of a periodic
target is forced per period, for every initial eastern suffix.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
open Rule30.Carrier (ray Agree)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


open Rule30.Transit.Wake (Closed Rail)
variable {x y : Row} {s n w m t j p : Nat}

def seen (b : Band) : Nat → Nat
  | 0 => 0
  | k+1 => let f := motion b k
           seen b k ||| (f.mask &&& f.bits)

theorem seen.high {b : Band} (h : Fits y 0 b) (u : (seen b p).testBit j=true) :
    ∃t, t<p ∧ ray y t j=true := by
  induction p with
  | zero => simp [seen] at u
  | succ p ih =>
    simp only [seen,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at u
    rcases u with u|⟨a,c⟩
    · obtain ⟨t,l,e⟩ := ih u
      exact ⟨t,by omega,e⟩
    exact ⟨p,by omega,((h.go p).known _ a).trans c⟩

def Lit (n w m p : Nat) :=
  (seen (exactBand n w) p ||| (2^(m-1)-1))%2^(n-1)=2^(n-1)-1

theorem Lit.high (h : Lit n w m p) (g : Holds y n w)
    (v : m-1≤j) (l : j<n-1) : ∃t,t<p ∧ ray y t j=true := by
  apply seen.high g.initial
  have e := congrArg (fun r : Nat => r.testBit j) h
  simp [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,Nat.testBit_or,
    l,Nat.not_lt.mpr v] at e
  exact e

theorem spread {i : Int} (a : Agree i x y) (k : t<p)
    (e : ray y t i=true) : Agree (i+1) (ray x p) (ray y p) := by
  have c : Agree (i+1) (ray x (t+1)) (ray y (t+1)) := by
    intro j l
    by_cases u : j≤i
    · exact a.after _ _ u
    rw [show j=i+1 by omega,Carrier.advance,Carrier.advance,
      a.after t _ (by omega),a.after t _ (by omega),show i+1-1=i by omega,
      e,localRule,localRule,Bool.true_or,Bool.true_or]
  rw [show p=t+1+(p-(t+1)) by omega,Carrier.add x (t+1),Carrier.add y (t+1)]
  exact c.after _

theorem advance (h : Lit n w m p) (f : Holds y n w) (l : 0<m)
    (c : Closed y p (↑n-1)) (a : Agree (↑m-1) x y)
    (u : m+s≤n) : Agree (↑m+↑s-1) (ray x (p*s)) y := by
  induction s with
  | zero => simpa only [Nat.mul_zero,Transit.Wake.start,Int.ofNat_zero,Int.add_zero] using a
  | succ s ih =>
    obtain ⟨t,k,b⟩ := h.high f (j:=m+s-1) (by omega) (by omega)
    rw [show (↑(m+s-1:Nat):Int)=↑m+↑s-1 by omega] at b
    have d := spread (ih (by omega)) k b
    rw [Nat.mul_succ,Carrier.add]
    exact fun i z => (d _ (by omega)).trans (c _ (by omega))

theorem Holds.agree (h : Holds x n w) (f : Holds y n w) : Agree (↑n-1) x y := by
  intro i l
  by_cases u : i<0
  · exact (h.west i (by omega)).trans (f.west _ (by omega)).symm
  rw [show i=(↑i.toNat:Int) by omega,h.known _ (by omega),f.known _ (by omega)]

theorem converge (h : Lit n w m p) (l : 0<m) (u : m≤n)
    (c : ∀y,Holds y n w → Rail y p (↑n))
    (a : Holds x m (w%2^m)) : Rail (ray x (p*(n-m))) p (↑n) := by
  let y : Row := fun j => if j<0 then stock j else w.testBit j.toNat
  have f : Holds y n w := by
    refine ⟨fun i l => if_pos (by omega),?_⟩
    intro i _
    exact if_neg (by omega)
  have g := c y f
  have d := advance h f l g.before (a.agree (f.trim u rfl)) (s:=n-m) (by omega)
  rw [show (↑m:Int)+↑(n-m:Nat)-1=↑n-1 by omega] at d
  exact g.load d
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
