import Rule30.TrackChimeShortClock

/-! The column just before the stationary guard has eleven distinct
five-bit phases. A six-bit forbidden word recognizes the first changed
sample without a phase reference or an initial polarity test. -/
namespace Rule30.TrackChime.Short
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word)
open Pulse.Pair (Prompt)
set_option Elab.async false
set_option maxHeartbeats 2000000

def allowed : Nat := 0x2850228044088000

def alarm (u v w r s t : Bool) : Bool :=
  !allowed.testBit (u.toNat+2*v.toNat+4*w.toNat+8*r.toNat+16*s.toNat+32*t.toNat)

def rhythm (n : Nat) := Flare.bit (17+39*↑n)

theorem phase (s k : Nat) : rhythm (s+k)=rhythm (s%11+k) := by
  unfold rhythm
  apply Flare.same
  omega

theorem legal (s : Nat) (b : Bool) :
    alarm (rhythm s) (rhythm (s+1)) (rhythm (s+2)) (rhythm (s+3))
      (rhythm (s+4)) (rhythm (s+5) ^^ b)=b := by
  have f (n : Fin 11) (c : Bool) :
      alarm (rhythm n.val) (rhythm (n.val+1)) (rhythm (n.val+2)) (rhythm (n.val+3))
        (rhythm (n.val+4)) (rhythm (n.val+5) ^^ c)=c := by decide +revert +kernel
  rw [show rhythm s=rhythm (s%11) from phase s 0,phase s 1,phase s 2,phase s 3,phase s 4,phase s 5]
  exact f ⟨s%11,by omega⟩ b

def station (t : Nat) := (t:Int)-1
def view (x : Row) (t s : Nat) := run x (t+s) (station t)
def probe (x : Row) (t s : Nat) :=
  alarm (view x t s) (view x t (s+1)) (view x t (s+2)) (view x t (s+3))
    (view x t (s+4)) (view x t (s+5))

variable {P w : Word} {j : Int} {t s u : Nat} {b : Bool}

theorem line (P w : Word) (s : Nat) : run (row P w) s (-1)=rhythm s := by
  rw [row,west _ _ _ (by decide)]
  rfl

theorem clean (h : Pulse.Signal (row P w) t j b) (a : j+↑u= -1) (l : s<u) :
    view (row P w) t s=rhythm s := by
  have v := Pulse.before h l
  rw [a,line] at v
  rw [view,show station t=Pulse.column t j u by unfold station Pulse.column;omega]
  exact v

theorem trip (h : Pulse.Signal (row P w) t j b) (a : j+↑u= -1) :
    view (row P w) t u=(rhythm u ^^ b) := by
  have v := Pulse.edge h u
  rw [a,line] at v
  rw [view,show station t=Pulse.column t j u by unfold station Pulse.column;omega]
  exact v

theorem prompt (h : Pulse.Signal (row P w) t j b) (a : j+↑u= -1) (d : 5≤u) :
    Prompt (probe (row P w) t) (u-5) b := by
  have v (k : Nat) (z : k<u) := clean h a z
  constructor
  · intro k l
    rw [probe,v _ (by omega),v _ (by omega),v _ (by omega),
      v _ (by omega),v _ (by omega),v _ (by omega)]
    simpa only [Bool.xor_false] using legal k false
  rw [probe,v _ (by omega),v _ (by omega),v _ (by omega),
    v _ (by omega),v _ (by omega),Nat.sub_add_cancel d,trip h a]
  have q := legal (u-5) b
  rw [Nat.sub_add_cancel d] at q
  exact q

end Rule30.TrackChime.Short
