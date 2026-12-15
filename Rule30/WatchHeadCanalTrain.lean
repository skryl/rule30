import Rule30.WatchHeadCanalFit

/-! Any Queue header can drive the same switch. One fixed offset
per inspected tape address gives a literal head value on a carrying
ray, followed by at least five zeros. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch
open Compass.Pulse (Word)
open Ruler (frame)
open HeadContact (Train)
open HeadSplit (above)

def form (z : Word) := HeadSplit.header z.length (Watched.pack z)

def seed (z : Word) : Row := fun i => if i≤0 then decide (i=0) else frame (form z) 1 i

theorem blank (z : Word) (i : Int) (hi : ↑z.length+1<i) : seed z i=false := by
  rw [seed,if_neg (by omega),frame,Int.natCast_one,run,Rule30.step,run,form,
    above _ _ _ (by omega),above _ _ _ (by omega),above _ _ _ (by omega)]
  rfl

def train (z : Word) : Train where
  seed := seed z
  site := 0
  period := HeadBoundary.power (z.length+2)
  active := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  start := ⟨by simp [seed],fun i h => by simp [seed,show i≤0 by omega,show i≠0 by omega]⟩
  ready := by
    intro i hi
    have h := HeadBoundary.returns (x:=seed z) (j:=0) (z.length+2)
      (fun i hi => blank z i (by omega)) 0 i hi
    simpa only [Nat.zero_add,Int.natCast_zero,Int.add_zero,run] using h

theorem power (z : Word) : (train z).period=2^((z.length+2-3)+1) := by
  rw [Nat.pow_succ']
  rfl

theorem retrieve (z : Word) (i : Int) (h : 0<i) :
    frame (seed z) ((train z).period-1) i=form z i := by
  have a : ∀ k≥(1:Int), seed z k=frame (form z) 1 k :=
    fun k hk => if_neg (by omega)
  have p := (train z).active
  rw [Ruler.same a _ _ (by omega),←Ruler.add,show 1+((train z).period-1)=(train z).period by omega]
  exact (HeadSplit.bare z.length (Watched.pack z)).ready i (by change 0≤i;omega)

def age (j : Nat) (w : Word) := launch 0 w+3*2^j

theorem aligned {j u : Nat} {w v : Word} {a : Bool}
    (h : launch 0 w+u=launch j (a::v)) :
    age j w+u=2^(j+1)*(4+a.toNat+4*body v) := by
  rw [age,show launch 0 w+3*2^j+u=launch 0 w+u+3*2^j by omega,h,formula,body,
    Nat.pow_succ,Nat.mul_assoc, Nat.mul_comm 3,←Nat.mul_add]
  congr 1
  omega

theorem tapRead (z : Word) {j u : Nat} {w v : Word} {a : Bool}
    (h : launch 0 w+u=launch j (a::v)) :
    (train z).phase (age j w+u) ((train z).ray (j+1))=a := by
  rw [aligned h,(train z).value]
  cases a <;> simp [show (4+4*body v)%2≠1 by omega,show (5+4*body v)%2=1 by omega]

theorem cleared (z : Word) {j u : Nat} {w v : Word} {a : Bool}
    (h : launch 0 w+u=launch j (a::v)) (hj : 4≤j)
    (i : Int) (l : (train z).ray (j+1)<i) (r : i≤(train z).ray (j+1)+5) :
    (train z).phase (age j w+u) i=false := by
  rw [aligned h]
  apply (train z).clear _ _ _ l
  have e := ((train z).bounds (j+1)).1
  unfold Train.ray at r
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch
