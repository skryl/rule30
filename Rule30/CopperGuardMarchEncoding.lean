import Rule30.CopperGuardMarchAlarm

/-!
One fixed period-533 left exterior and a blank right exterior.
Only the length class and literal Binary age of the input enter
the loader. The two lengths in each class use the same geometry.
-/
namespace Rule30.Copper.GuardMarch
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal (Lower wall wall_read)
open Pulse (Word)

def number (w : Word) := (w.length-4)/12
def spare (n : Nat) := 13-(4+(links n-tick n))%13
def floor (n : Nat) : Int := -41*↑(spare n)
def width (n : Nat) := (9-station n-floor n).toNat
def load (n : Nat) (w : Word) := Copper.place (prepare n w) (station n)
def encoding : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start w := floor (number w)+1
  data w := List.ofFn fun i : Fin (width (number w)) =>
    load (number w) w (floor (number w)+1+↑i.val)

variable (n : Nat) (b : Bool)

theorem size : number (input n b)=n := by
  obtain ⟨a,h⟩ := lengthInput n
  unfold count at a h
  unfold number
  cases b <;> omega

theorem shifted : Lower (start n b) (floor n) 0 := by
  have g := (Coupler.downstream (left n b) (links n-tick n+spare n)).phase
    (u:=0) (by unfold spare;omega)
  have := reserved n
  intro i
  rw [start,Copper.place,show station n+(floor n-↑i)=
    west n-41*↑(links n-tick n+spare n:Nat)-↑i by unfold floor west station;omega,g]

theorem support (i : Int) (h : 9-station n<i) : start n b i=false := by
  let j := (station n+i).toNat
  have a : 10≤j := by unfold j;omega
  rw [start,Copper.place,show station n+i=0+↑j by unfold j;omega,stable]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x2ff<2^10)
    (Nat.pow_le_pow_right (by decide) a))

private theorem zeroTail (j : Nat) : (⟨[false],by decide⟩ : Period).read j=false := by
  simp [Period.read]

theorem loading : load n (input n b)=start n b := by unfold load start seed;rfl

theorem installed : encoding.row (input n b)=start n b := by
  funext i
  rw [Encoding.row]
  dsimp only [encoding]
  simp only [size,loading]
  by_cases h : i≤floor n
  · rw [if_pos (by omega),wall_read]
    have z := shifted n b (floor n+1-i-1).toNat
    rw [show floor n-↑(floor n+1-i-1).toNat=i by omega] at z
    exact z.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,size,loading,
      show floor n+1+↑(i-(floor n+1)).toNat=i by omega]
  rename_i a
  simp only [List.length_ofFn,width,size] at a
  rw [support n b i (by omega)]
  exact zeroTail _

theorem geometry :
    encoding.start (input n b)=floor n+1 ∧
    (encoding.data (input n b)).length=width n := by simp [encoding,size]

theorem physical (t : Nat) (i : Int) :
    Ruler.frame (encoding.row (input n b)) t (i-station n)=Ruler.frame (seed n b) t i := by
  rw [installed,Ruler.frame,Ruler.frame,show i-station n+↑t=i+↑t-station n by omega,translated]

end Rule30.Copper.GuardMarch
