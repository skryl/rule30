import Rule30.TrackSyncDelay

/-! A common odd multiple for every input at one width. The list
uses all words, even those outside the specified family. -/
namespace Rule30.TrackSync
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500


def population : Nat → List Word
  | 0 => [[]]
  | k+1 => (population k).map (false::·) ++ (population k).map (true::·)

theorem included (w : Word) : w∈population w.length := by
  induction w with
  | nil => simp [population]
  | cons b w ih =>
    rw [List.length_cons,population,List.mem_append]
    cases b
    · exact Or.inl (List.mem_map.mpr ⟨_,ih,rfl⟩)
    exact Or.inr (List.mem_map.mpr ⟨_,ih,rfl⟩)

def odd (x : Nat) := 2*(x/2)+1

def shared (h : Nat) : List Word → Nat
  | [] => 1
  | w::v => odd (duration h w)*shared h v

theorem sharedOdd (h : Nat) (v : List Word) : shared h v%2=1 := by
  induction v with
  | nil => rfl
  | cons w v ih =>
    rw [shared,Nat.mul_mod,ih,show odd (duration h w)%2=1 by unfold odd;omega]

theorem common (h : Nat) (v : List Word) (w : Word) (e : w∈v) :
    odd (duration h w) ∣ shared h v := by
  induction v with
  | nil => cases e
  | cons z v ih =>
    rw [shared]
    rcases List.mem_cons.mp e with rfl|a
    · exact Nat.dvd_mul_right ..
    exact Nat.dvd_mul_left_of_dvd (ih a) _

def calendar (h : Nat) := shared h (population (size h))
def factor (h : Nat) (w : Word) := odd (calendar h/duration h w)

theorem factorOdd (h : Nat) (w : Word) : factor h w%2=1 := by
  unfold factor odd;omega

theorem scaled {h : Nat} {w : Word} {b : Bool} (g : Good h w b) :
    factor h w*duration h w=calendar h := by
  have j := included w
  rw [g.1] at j
  have e := common h _ w j
  rw [show odd (duration h w)=duration h w by unfold odd;have := g.odd;omega] at e
  have d : calendar h/duration h w*duration h w=calendar h := Nat.div_mul_cancel e
  have c : calendar h%2=1 := sharedOdd _ _
  rw [←d,Nat.mul_mod,g.odd,Nat.mul_one,Nat.mod_mod] at c
  rw [factor,show odd (calendar h/duration h w)=calendar h/duration h w by unfold odd;omega,d]

end Rule30.TrackSync
