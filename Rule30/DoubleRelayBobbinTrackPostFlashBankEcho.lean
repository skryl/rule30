import Rule30.DoubleRelayBobbinTrackPostFlashBankFilm
import Rule30.RayPeriod

/-! A common return period covers all probes and the whole receiver
column through its deadline. The bound uses the right blank tail.
It is independent of every input and of the chosen replacements. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Bank
open Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false

def depth (n : Nat) := ((east n).toNat+9+deadline n)/2
def period (n : Nat) := 2^((deadline n).log2+1+depth n)

theorem wide (n : Nat) :
    65*n+65<deadline n ∧ east n+8≤deadline n ∧ 27*↑n+30<east n := by
  simp only [east,mouth,deadline,Pin.due,Pin.place,date]
  omega

theorem large (n : Nat) : deadline n < period n :=
  Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))

def Covers (n : Nat) (x : Row) (v : Bits) :=
  ∀j : Int,-↑(deadline n)≤j → x j=row v j

theorem echo (v : Bits) : Covers v.length (Ruler.frame (row v) (period v.length)) v := by
  intro j l
  let n := v.length
  have g := wide v.length
  have e : depth v.length≤deadline v.length := by unfold depth;omega
  have z := RayPeriod.blank (blank v) (depth v.length) ((deadline v.length).log2+1)
    (Nat.lt_of_le_of_lt e Nat.lt_log2_self) 0 j (by unfold depth;omega)
  rwa [Nat.zero_add,Ruler.origin] at z

/-- Interventions are simultaneous assignments to three cells of
one emitted word. At all other dates, the whole row is unchanged. -/
def patch (v : Bits) (t : Nat) (x : Row) :=
  if g : t/65<v.length then
    if t=dateAt (t/65) then overwrite x (pin v.length (t/65)) v[t/65] else x
  else x

def play (x : Row) (v : Bits) : Nat → Row
  | 0 => x
  | t+1 => patch v (t+1) (Rule30.step (play x v t))

variable {u v : Bits} {x y : Row} {t n : Nat}

theorem film_step (s : u.length=v.length) (t : Nat) :
    trial u v (t+1)=patch v (t+1) (Rule30.step (trial u v t)) := by
  rw [patch]
  split
  next g =>
    split
    next e =>
      have eq := replace s g
      rw [←e,show 65*((t+1)/65)+2=t by unfold dateAt at e;omega] at eq
      exact eq
    apply continuity s
    intro i h
    unfold dateAt at *
    omega
  apply continuity s
  intro i h
  unfold dateAt
  omega

theorem exactFilm (s : u.length=v.length) (t : Nat) :
    play (row u) v t=trial u v t := by
  induction t with
  | zero => exact (origin ..).symm
  | succ t ih => rw [play,ih,←film_step s]

theorem ordinary (v : Bits) (t : Nat) : play (row v) v t=run (row v) t :=
  (exactFilm rfl t).trans (natural ..)

theorem samePatch (v : Bits) (t : Nat) (j : Int) (h : x j=y j) :
    patch v t x j=patch v t y j := by
  unfold patch
  split
  · split
    · simp only [overwrite,h]
    exact h
  exact h

theorem Covers.read (h : Covers n x u) (s : u.length=v.length) (t : Nat)
    (j : Int) (l : ↑t-↑(deadline n)≤j) :
    play x v t j=trial u v t j := by
  induction t generalizing j with
  | zero =>
    rw [play,origin]
    exact h _ (by omega)
  | succ t ih =>
    rw [play,film_step s]
    apply samePatch
    rw [Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

/-- The next start is a coordinate change only. -/
def next (x : Row) (v : Bits) : Row :=
  fun j => play x v (period v.length) (j+↑(period v.length))

theorem Covers.next (h : Covers v.length x u) (s : u.length=v.length) :
    Covers v.length (Bank.next x v) v := by
  intro j l
  have b := (wide v.length).1
  have a := large v.length
  rw [Bank.next,h.read s _ _ (by omega),full s (by unfold passed;omega)]
  exact echo v _ l

theorem Covers.column (h : Covers v.length x u) (s : u.length=v.length)
    (t : Nat) (l : t≤deadline v.length) :
    play x v t 2=run (row v) t 2 :=
  (h.read s t 2 (by omega)).trans (Bank.column s t)

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Bank
