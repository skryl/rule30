import Rule30.CompassSirenWake

/-!
Start comparing the westbound pulses to the current record. A
strictly longer pulse replaces it. The third replacement occurs
at a tick whose residue modulo seven identifies a pair of ones,
for every cursor, header and suffix. No depth or expected time
appears in the test. The period P is fixed by the program.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Siren.Wake

open Ruler (frame)
open Queue (panel body)
open Pulse (Word)

def Record (P : Nat) (x : Row) (d : Nat) : Prop :=
  0<d ∧ Longer x (frame x (P*d)) ∧
    ∀ k, 0<k → k<d → ¬Longer x (frame x (P*k))

def Third (P : Nat) (x : Row) (d : Nat) : Prop :=
  ∃ a b c, Record P x a ∧ Record P (frame x (P*a)) b ∧
    Record P (frame x (P*(a+b))) c ∧ d=a+b+c

def bright (t : Nat) := t%7=3 ∨ t%7=5 ∨ t%7=6

def Send (P : Nat) (x : Row) := ∃ d, Third P x d ∧ bright (P*d)

theorem Record.unique {P : Nat} {x : Row} {a b : Nat}
    (h : Record P x a) (g : Record P x b) : a=b := by
  by_cases l : a<b
  · exact False.elim (g.2.2 a h.1 l h.2.1)
  by_cases r : b<a
  · exact False.elim (h.2.2 b g.1 r g.2.1)
  omega

theorem Third.unique {P : Nat} {x : Row} {d e : Nat}
    (h : Third P x d) (g : Third P x e) : d=e := by
  obtain ⟨a,b,c,u,v,w,rfl⟩ := h
  obtain ⟨i,j,k,h,g,f,rfl⟩ := g
  cases u.unique h
  cases v.unique g
  cases w.unique f
  rfl

variable (p : CTS.Program)

private theorem higher {x : Row} {s j : Nat} (h : (panel p).touch x j) (a : 0<s) :
    Longer x ((panel p).stream s) ↔ 2^(j+1) ∣ s := by
  obtain ⟨k,m,rfl⟩ := Ruler.decompose s a
  have u := (panel p).tagged k m
  rw [longer h u]
  constructor
  · exact fun g => Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 g) _
  intro d
  by_cases z : j<k
  · exact z
  have b := ((panel p).blank ..).mp (((panel p).reset ..).mpr d)
  have := (panel p).geometry k
  have v := b.2 _ ((panel p).decreasing (show k<j+1 by omega)) (by omega)
  rw [u.2] at v
  contradiction

theorem first {s j m : Nat} (h : s=2^j*(2*m+1)) :
    Record (panel p).P ((panel p).stream s) (2^j) := by
  have u : (panel p).touch ((panel p).stream s) j := by rw [h];exact (panel p).tagged ..
  have v (k : Nat) (l : 0<k) :
      Longer ((panel p).stream s) (frame ((panel p).stream s) ((panel p).P*k)) ↔
        2^(j+1) ∣ s+k := by
    change Longer _ ((panel p).after _ k) ↔ _
    rw [(panel p).clock,higher p u (by omega)]
  have pos := Nat.two_pow_pos j
  refine ⟨pos,(v _ pos).mpr ⟨m+1,?_⟩,?_⟩
  · rw [h,Nat.pow_succ,Nat.mul_assoc,←Nat.mul_succ,show (2*m+1).succ=2*(m+1) by omega]
  intro k lo hi g
  have d : 2^j ∣ s+k := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) ((v k lo).mp g)
  have e : 2^j ∣ s := by rw [h];exact Nat.dvd_mul_right ..
  have := Nat.le_of_dvd lo ((Nat.dvd_add_iff_right e).mpr d)
  omega

theorem leg (j : Nat) (w : Word) (d r : Nat)
    (h : ∃ k, body w+1+d=2^r*(2*k+1)) :
    Record (panel p).P (frame (Queue.install p j w) ((panel p).P*(2^j*d))) (2^j*2^r) := by
  obtain ⟨k,g⟩ := h
  change Record _ ((panel p).after ((panel p).stream (Queue.launch j w)) _) _
  rw [(panel p).clock,Queue.formula,←Nat.mul_add,g,←Nat.mul_assoc,←Nat.pow_add]
  exact first p rfl

def amount : Word → Nat
  | [] => 7
  | false::_ => 11
  | true::true::_ => 73
  | _ => 25

private theorem factors (w : Word) :
    ∃ r t : Nat, (∃ k, body w+1+1=2^r*(2*k+1)) ∧
      (∃ k, body w+1+(1+2^r)=2^t*(2*k+1)) ∧ amount w=1+2^r+2^t := by
  cases w with
  | nil => exact ⟨1,2,⟨0,rfl⟩,⟨0,rfl⟩,rfl⟩
  | cons b w =>
    cases b
    · refine ⟨1,3,⟨1+2*body w,?_⟩,⟨body w/2,?_⟩,rfl⟩ <;>
        have := Queue.twice w <;> simp [body,Bool.toNat] <;> omega
    have u : ∃ k, body (true::w)+1+1=2^3*(2*k+1) := by
      refine ⟨body w/2,?_⟩
      have := Queue.twice w
      simp [body,Bool.toNat];omega
    cases w with
    | nil => exact ⟨3,4,u,⟨0,rfl⟩,rfl⟩
    | cons b w =>
      cases b
      · exact ⟨3,4,u,⟨1+2*body w,by simp [body,Bool.toNat];omega⟩,rfl⟩
      refine ⟨3,6,u,⟨body w/2,?_⟩,rfl⟩
      have := Queue.twice w
      simp [body,Bool.toNat];omega

theorem clock (j : Nat) (w : Word) :
    Third (panel p).P (Queue.install p j w) (2^j*amount w) := by
  obtain ⟨r,t,u,v,e⟩ := factors w
  have a := leg p j w 0 0 ⟨body w/2,by rw [Queue.twice];simp⟩
  have b := leg p j w 1 r u
  have c := leg p j w (1+2^r) t v
  simp only [Nat.pow_zero,Nat.mul_one,Nat.mul_zero,Ruler.origin] at a b
  rw [Nat.mul_add,Nat.mul_one] at c
  exact ⟨_,_,_,a,b,c,by rw [e,Nat.mul_add,Nat.mul_add,Nat.mul_one]⟩

private theorem double (n : Nat) : bright (2*n) ↔ bright n := by unfold bright;omega

theorem dyadic (j n : Nat) : bright (2^j*n) ↔ bright n := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,double,ih]

private theorem fixed (n : Nat) : bright ((panel p).P*n) ↔ bright n := by
  change bright (2*2^((Queue.data p).length+2-3)*2^4*n) ↔ _
  rw [Nat.mul_assoc,Nat.mul_assoc,double,dyadic,dyadic]

theorem signal (j : Nat) (w : Word) :
    Send (panel p).P (Queue.install p j w) ↔ ∃ z, w=true::true::z := by
  have e : bright ((panel p).P*(2^j*amount w)) ↔ ∃ z, w=true::true::z := by
    rw [fixed,dyadic]
    match w with
    | [] | false::_ | [true] | true::false::_ | true::true::_ =>
      simp [amount,bright]
  exact ⟨fun ⟨_,h,g⟩ => e.mp (h.unique (clock p j w) ▸ g),
    fun h => ⟨_,clock p j w,e.mpr h⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Siren.Wake
