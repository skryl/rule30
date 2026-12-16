import Rule30.TrackChimeConeBoard

/-! At any odd multiple of a dyadic period, a six-sample vertical
detector will report. The waiting times increase strictly with rank. -/
namespace Rule30.TrackChime.Cone
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue
open Short (Loss rhythm station view)
set_option Elab.async false
set_option maxHeartbeats 1500000

def rank (i : Nat) := 3*i+13
def half (p : CTS.Program) (w : Word) (i : Nat) := period p w*2^rank i
def lag (p : CTS.Program) (w : Word) (i d : Nat) := (-(clock p w).tap (rank i+d)-1).toNat

theorem large (p : CTS.Program) (w : Word) (i : Nat) : 8192≤half p w i := by
  have f : 2^13≤2^rank i := Nat.pow_le_pow_right (by decide) (by unfold rank;omega)
  obtain ⟨u,g⟩ := dyadic p w
  rw [half,g]
  exact Nat.le_trans f (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

theorem bounds (p : CTS.Program) (w : Word) (i d : Nat) :
    5+3*i+d≤lag p w i d ∧ lag p w i d≤half p w i*2^d+6 ∧
    (clock p w).tap (rank i+d)+↑(lag p w i d)= -1 := by
  have a := depth p w (rank i+d)
  have e := floor p w (rank i+d)
  rw [Nat.pow_add 2 (rank i),←Nat.mul_assoc] at e
  unfold lag half
  unfold rank at a e ⊢
  omega

theorem growing (p : CTS.Program) (w : Word) (i : Nat) {d r : Nat} (f : d<r) :
    lag p w i d<lag p w i r := by
  have a := (bounds p w i d).2.2
  have b := (bounds p w i r).2.2
  have e := (clock p w).decreasing (Nat.add_lt_add_left f (rank i))
  omega

variable {p : CTS.Program} {w : Word} {j : Int} {t u : Nat}

def Forecast (x : Row) (t u : Nat) :=
  (∀k,k<u → view x t k=Short.rhythm k) ∧ view x t u=(!Short.rhythm u)

theorem prompt (h : Pulse.Signal (row p w) t j true) (a : j+↑u= -1) (d : 5≤u) :
    Loss (row p w) t u ∧ Forecast (row p w) t u := by
  have z (k : Nat) : run (row p w) k (-1)=Short.rhythm k := by
    rw [row,Short.west _ _ _ (by decide)]
    rfl
  have r : station t=Pulse.column t j u := by unfold station Pulse.column;omega
  have v (k : Nat) (l : k<u) : view (row p w) t k=Short.rhythm k := by
    rw [view,r,Pulse.before h l,a,z]
  have e : view (row p w) t u=(Short.rhythm u ^^ true) := by
    rw [view,r,Pulse.edge h,a,z]
  refine ⟨⟨d,?_,?_⟩, v, by rw [e,Bool.xor_true]⟩
  · intro k l
    rw [Short.probe,v _ (by omega),v _ (by omega),v _ (by omega),
      v _ (by omega),v _ (by omega),v _ (by omega)]
    simpa only [Bool.xor_false] using Short.legal k false
  rw [Short.probe,v _ (by omega),v _ (by omega),v _ (by omega),
    v _ (by omega),v _ (by omega),Nat.sub_add_cancel d,e]
  have q := Short.legal (u-5) true
  rw [Nat.sub_add_cancel d] at q
  exact q

theorem detect (p : CTS.Program) (w : Word) (i d k : Nat) (l : k%2=1) :
    Loss (row p w) (half p w i*(2^d*k)) (lag p w i d) ∧
    Forecast (row p w) (half p w i*(2^d*k)) (lag p w i d) := by
  have f := Short.odd (clock p w) (rank i+d) k l
  rw [show (clock p w).x=row p w from rfl,show (clock p w).P=period p w from rfl,
    Nat.pow_add 2 (rank i),←Nat.mul_assoc,Nat.mul_assoc _ (2^d)] at f
  have a := bounds p w i d
  exact prompt f a.2.2 (by omega)

def wait (x : Row) (t q : Nat) := Short.lossAt x t (3*q)

structure LossTime (x : Row) (t q n : Nat) : Prop where
  actual : Loss x t n
  forecast : Forecast x t n
  reading : wait x t q=n
  fast : n<9*q

theorem exactAge (p : CTS.Program) (w : Word) (i d k : Nat) (l : d≤3)
    (h : k%2^(d+1)=2^d) :
    LossTime (row p w) (half p w i*k) (half p w i) (lag p w i d) := by
  have v : ∃a,k=2^d*a ∧ a%2=1 := by
    have g := Nat.mod_add_div k (2^(d+1))
    rw [h,Nat.pow_succ, Nat.mul_assoc] at g
    refine ⟨1+2*(k/2^(d+1)),?_,by omega⟩
    rw [Nat.mul_add,Nat.mul_one]
    exact g.symm
  obtain ⟨a,rfl,b⟩ := v
  obtain ⟨e,f⟩ := detect p w i d a b
  have z := (bounds p w i d).2.1
  have m : half p w i*2^d≤half p w i*8 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) l)
  have := large p w i
  exact ⟨e, f, Short.exactWait e.1 e.2 (by omega), by omega⟩

end Rule30.TrackChime.Cone
