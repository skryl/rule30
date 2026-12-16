import Rule30.QueueDialUnisonClock

/-! Dilation preserves all the pertinent addresses and the
literal five-cell collision, even with a source prehistory. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Unison
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
open Collision (machine input now late price strobe tail q Wire sample)
set_option maxRecDepth 4096

namespace Rate
variable (r : Rate) (n : Nat) (b : Bool) (u : Nat)
theorem original (j : Nat) (x : Int) (l : 0≤x)
    (g : (Collision.clock n b 0).tap j=Collision.anchor n b 0+x) :
    Rightmost (frame (Collision.bankRow n b) (Collision.period*2^j))
      (Collision.bankRow n b) x := by
  have h := Ruler.front ((Collision.clock n b 0).change j) (Collision.early b)
  change Rightmost (frame (frame (Collision.seed n b 0) (Collision.period*2^j)) (Collision.early b))
    _ _ at h
  rw [←Ruler.add,Nat.add_comm,Ruler.add,g] at h
  have f := Copper.Atlas.shiftFlip h (Collision.anchor n b 0)
  rw [show Collision.anchor n b 0+x-Collision.anchor n b 0=x by omega] at f
  apply Copper.GuardMeet.transfer f
  intro i k
  rw [Copper.place,Collision.old n b 0 _ (by omega),
    show Collision.anchor n b 0+i-Collision.anchor n b 0=i by omega]

theorem position (j : Nat) (x : Int) (l : 0≤x)
    (g : (Collision.clock n b 0).tap j=Collision.anchor n b 0+x) :
    (r.clock n b u).tap j=r.ray n b u+x := by
  have h := Ruler.front ((r.clock n b u).change j) (r.stride*strobe b 5)
  change Rightmost (frame (frame (r.init n b u) (r.stride*2^j)) (r.stride*strobe b 5)) _ _ at h
  rw [←Ruler.add,Nat.add_comm,Ruler.add] at h
  apply h.unique
  have f := Copper.Atlas.shiftFlip (Copper.Fuse.oddChange (original n b j x l g) r.odd)
    (-r.ray n b u)
  rw [show x- -r.ray n b u=r.ray n b u+x by omega] at f
  rw [show r.stride*2^j=r.scale*(Collision.period*2^j) by
    rw [stride,Collision.tickSize,Nat.mul_comm 512,Nat.mul_assoc]]
  apply Copper.GuardMeet.transfer f
  intro i k
  rw [r.stage _ _ _ _ (by omega),Copper.place,show -r.ray n b u+i=i-r.ray n b u by omega]

theorem head :
    (r.clock n b u).tap (late n+1)+↑(r.stride*strobe b (late n))=(r.cable n b u).tip := by
  have e := r.position n b u (late n+1) 0 (Int.le_refl _) (by rw [Collision.head,Int.add_zero])
  rw [e,ray,origin,Wire.home,show (r.cable n b u).time=r.offset+r.stride*strobe b (late n) by rfl]
  omega

def highAt := r.oldSite n b u+↑(Collision.width n b)
def spot := r.highAt n b u-2

theorem oldTaps :
    (r.clock n b u).tap 6+↑(r.stride*strobe b 5)=r.highAt n b u ∧
    (r.clock n b u).tap 7+↑(r.stride*strobe b 5)=r.highAt n b u-3 := by
  have p := Collision.lowerBound n b
  obtain ⟨a,g,_⟩ := Collision.taps n b 0
  simp only [Collision.left,Collision.right] at a g
  have a₀ := r.position n b u 6 (↑(Collision.width n b)) (by omega) (by omega)
  have g₀ := r.position n b u 7 (↑(Collision.width n b)-3) (by omega) (by omega)
  rw [a₀,g₀]
  unfold highAt oldSite ray loss date
  omega

theorem matchOld (i : Int) (l : i≤4) :
    run (r.seed n b u) (r.loss b) (r.highAt n b u-i)=
    run (Collision.seed n b 0) (Collision.early b) (Collision.right n b 0-i) := by
  have h := Collision.lowerBound n b
  rw [Collision.pixel _ _ _ _ l,highAt,oldSite,
    show r.origin n b u+↑(r.loss b)+↑(Collision.width n b)-i=
    r.origin n b u+(↑(Collision.width n b)-i)+↑(r.loss b) by omega,
    ←frame,r.old _ _ _ _ (by omega),
    show r.origin n b u+(↑(Collision.width n b)-i)-r.origin n b u=↑(Collision.width n b)-i by omega,
    initial,Collision.upper _ _ _ (by omega)]
  rfl

theorem lossAt :
    let j := r.highAt n b u
    let x := run (r.seed n b u) (r.loss b)
    x j=b ∧ x (j-3)=b ∧ run x 1 (j-3)=b ∧ run x 1 (j-2)=b ∧ run x 1 (j-1)=b ∧
    run x 2 (j-2)=false ∧ run (Copper.flip x (j-3)) 2 (j-2)=b := by
  let j := r.highAt n b u
  let x := run (r.seed n b u) (r.loss b)
  have a : x j=b := by
    simpa only [Int.sub_zero] using (r.matchOld n b u 0 (by decide)).trans
      (by rw [Int.sub_zero];exact (Collision.taps n b 0).2.2.1)
  have c : x (j-3)=b := (r.matchOld n b u 3 (by decide)).trans (Collision.taps n b 0).2.2.2
  have f : x (j-1)=false := (r.matchOld n b u 1 (by decide)).trans
    (Collision.clean n b 0 1 (by decide) (by decide))
  have k : x (j-2)=false := (r.matchOld n b u 2 (by decide)).trans
    (Collision.clean n b 0 2 (by decide) (by decide))
  have z : x (j-4)=false := (r.matchOld n b u 4 (by decide)).trans (Collision.pad n b 0)
  have g := Collision.collide x j b b z c k f a
  have h := Collision.collide (Copper.flip x (j-3)) j b (!b) (by rw [Copper.flip,if_neg (by omega),z])
    (by rw [Copper.flip,if_pos rfl,c]) (by rw [Copper.flip,if_neg (by omega),k])
    (by rw [Copper.flip,if_neg (by omega),f]) (by rw [Copper.flip,if_neg (by omega),a])
  exact ⟨a,c,g.1,g.2.1,g.2.2.1,g.2.2.2.trans (by cases b <;> rfl),
    h.2.2.2.trans (by cases b <;> rfl)⟩

end Rate
end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Unison
