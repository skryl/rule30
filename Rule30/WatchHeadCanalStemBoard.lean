import Rule30.WatchHeadCanalStemInvisible

/-! Use the same western preparation as Sprout. The number of
occupied header cells is unbounded. Each installation has an
ordinary finite patch, the Canal wall and a blank upper tail. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stem
open Compass.Pulse (Word)
open Sprout (root)

variable (n : Nat) (a b c : Bool)

theorem original :
    Header (Sprout.place n a b c) (root n+44) 3 := by
  have g := (Sprout.upper n a b c).higher 44
  rw [show Sprout.bits a b c >>> 44=0x354 by
    cases a <;> cases b <;> cases c <;> decide +kernel] at g
  intro i
  change Sprout.place n a b c (root n+↑(44:Nat)+↑i)=_
  rw [g]
  by_cases l : i<10
  · exact (by decide +kernel : ∀ j : Fin 10, (0x354:Nat).testBit j.val=field 3 false j.val) ⟨i,l⟩
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x354<2^10)
    (Nat.pow_le_pow_right (by decide) (by omega))),field,if_neg (by omega)]
  exact (decide_eq_false (by omega)).symm

def board : Base := ⟨Sprout.sender n a b c,rfl,⟨3,original n a b c⟩⟩

def place (k : Nat) := (board n a b c).row k

theorem below (k : Nat) (i : Int) (h : i<root n+44) :
    place n a b c k i=Sprout.place n a b c i :=
  ((board n a b c).agree k).west i h

theorem bottom (k : Nat) : Lower (place n a b c k) (site n) 0 := by
  intro i
  rw [below n a b c k _ (by rw [(Sprout.coordinates n).2.1];omega)]
  exact Sprout.bed.bottom n (Sprout.bits a b c) i

def layout (n k : Nat) (w : Word) :=
  place n (w.head?.getD false) (w.tail.head?.getD false) (w.tail.tail.head?.getD false) k

def width (k : Nat) := 1073684+2*k

def encode (n k : Nat) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start _ := site n+1
  data w := List.ofFn fun i : Fin (width k) => layout n k w (site n+1+↑i.val)

theorem installed (k : Nat) : (encode n k).row [a,b,c]=place n a b c k := by
  funext i
  rw [Encoding.row]
  dsimp only [encode]
  by_cases e : i≤site n
  · rw [if_pos (by omega),wall_read]
    have p := bottom n a b c k (site n+1-i-1).toNat
    rw [show site n-↑(site n+1-i-1).toNat=i by omega] at p
    exact p.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,show site n+1+↑(i-(site n+1)).toNat=i by omega]
    rfl
  rename_i u
  simp only [List.length_ofFn,width] at u ⊢
  have p := (board n a b c).bounded k i (by
    change root n+44+↑(2*k+3:Nat)<i
    rw [(Sprout.coordinates n).2.1]
    omega)
  rw [place,p]
  simp [Period.read]

theorem large : 2≤(board n a b c).c.d := by
  change 2≤root n+44
  rw [(Sprout.coordinates n).2.1]
  unfold site
  omega

theorem signal (k t : Nat) :
    Watched.alarm.fires (run (place n a b c k) t) ↔
      Watched.alarm.fires (run (Sprout.place n a b c) t) :=
  ((board n a b c).paired k).trace Watched.alarm (large n a b c) t

theorem silent (k : Nat) :
    ¬Watched.alarm.eventually (place n a false c k) := by
  rintro ⟨t,h⟩
  exact Sprout.silent n a c ⟨t,(signal n a false c k t).mp h⟩

theorem report (k : Nat) :
    Watched.Control.First (place n a true false k) (Sprout.stamp n a) := by
  have h := Sprout.report n a
  exact ⟨(signal n a true false k _).mpr h.1,
    fun t l g => h.2 t l ((signal n a true false k _).mp g)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stem
