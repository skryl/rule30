import Rule30.TrackReturnResult

/-! Two logarithmic searches in an arbitrary antiperiodic waveform.
Find 001, so that both initial contacts are low. -/
namespace Rule30.TrackGather
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal hiding start period
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track hiding address
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500
open TrackSync (Good payload table size index address pin start duration)

open TrackReturn (Batch floorTime jump depth)
open TrackSync (origin period message words)

open TrackReturn (bisect finds)
variable (f : Nat → Bool)

def narrow : Nat → Nat → Nat → Nat
  | 0,l,_ => l
  | j+1,l,r =>
    let m := l+2^j
    if r≤m+1 then narrow j l r
    else if f m then narrow j l m
    else if f (m+1) then narrow j l (m+1)
    else narrow j m r

theorem bracket (j l r : Nat) (a : f l=false) (b : f (l+1)=false)
    (c : f r=true) (d : l<r) (e : r≤l+2^j+1) :
    let i := narrow f j l r
    f i=false ∧ f (i+1)=false ∧ f (i+2)=true := by
  induction j generalizing l r with
  | zero =>
    have s : l+1≠r := by intro h;rw [h,c] at b;cases b
    have p : r=l+2 := by rw [Nat.pow_zero] at e;omega
    exact ⟨a,b,p ▸ c⟩
  | succ j ih =>
    rw [narrow]
    dsimp only
    have u := Nat.two_pow_pos j
    rw [Nat.pow_succ] at e
    split
    · exact ih l r a b c d (by omega)
    split
    · exact ih l _ a b (by assumption) (by omega) (by omega)
    next h =>
      split
      · exact ih l _ a b (by assumption) (by omega) (by omega)
      next g =>
        exact ih _ _ (Bool.eq_false_iff.mpr h) (Bool.eq_false_iff.mpr g) c (by omega) (by omega)

def striped (i : Nat) := f i ^^ decide (i%2=1)
def pick (j : Nat) := bisect (striped f) j 0
def pair (j : Nat) := if f (pick f j) then pick f j+2^j else pick f j
def startAt (j : Nat) := narrow f j (pair f j) (pair f j+2^j)

theorem repeated (j : Nat) (e : 0<j) (z : f 0=false)
    (s : ∀i, f (i+2^j)=(!f i)) :
    f (pair f j)=false ∧ f (pair f j+1)=false := by
  have a : striped f 0=false := by rw [striped,z];decide
  have t := s 0
  have u : 2^j%2≠1 := by
    have h := Nat.pow_dvd_pow 2 e
    rw [Nat.pow_one] at h;omega
  have b : striped f (0+2^j)=true := by
    rw [striped,t,z,Nat.zero_add,decide_eq_false u];decide
  have w := (finds _ j _ a b).2.2
  let k := pick f j
  change striped f k=false ∧ striped f (k+1)=true at w
  rw [striped,striped] at w
  have same : f k=f (k+1) := by
    by_cases p : k%2=1
    · rw [decide_eq_true p,decide_eq_false (show (k+1)%2≠1 by omega)] at w
      simp at w;rw [w.1,w.2]
    rw [decide_eq_false p,decide_eq_true (show (k+1)%2=1 by omega)] at w
    simp at w;rw [w.1,w.2]
  change f (if f k then k+2^j else k)=false ∧ f ((if f k then k+2^j else k)+1)=false
  cases v : f k
  · exact ⟨v,same.symm.trans v⟩
  rw [if_pos rfl,Nat.add_right_comm k,s,s,←same,v];decide

theorem triple (j : Nat) (e : 0<j) (z : f 0=false)
    (s : ∀i, f (i+2^j)=(!f i)) :
    f (startAt f j)=false ∧ f (startAt f j+1)=false ∧ f (startAt f j+2)=true := by
  have h := repeated f j e z s
  exact bracket f j _ _ h.1 h.2 (by rw [s,h.1];rfl)
    (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)) (Nat.le_succ _)

end Rule30.TrackGather
