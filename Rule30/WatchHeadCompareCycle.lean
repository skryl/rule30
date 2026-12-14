import Rule30.WatchHeadCompareReplay

/-!
On every indicated repeat, the freshly written B cell reaches the
same relative detector on an equality hit. Its replacement changes
which of the two records gets the write. Likewise the comparison
cell itself suffices to switch the write. These replacement tests
are separate from the unmodified, indefinitely growing orbit.
-/
namespace Rule30.HeadCompare.Case
open HeadBalances (Form)
open PhaseReader (atSite)

variable (c : Case)

def beginTime (n : Nat) := c.offset n+512
def center (n : Nat) := (c.offset n:Int)+1035

theorem signal (n : Nat) :
    let j := (c.new n).right-15
    let t := c.offset n
    run c.seed t (j-512)=(!HeadSplit.odd (c.new n).b) ∧
    run c.seed (t+512) j=HeadSplit.odd (c.new n).b := by
  obtain ⟨v,w⟩ := c.same_orbit n
  have a := (Form.port v).read.2.2.1
  have b := (Form.port w).read.2.2.1
  have e := (c.growth n).2.2.1
  have f := c.locations n
  have p := c.prior_positions
  dsimp only
  rw [show (c.new n).right-15-512=(c.old n).right+(-15) by omega]
  simp only [atSite,HeadBalances.Counts.bits] at a b
  rw [show (c.new n).right-15=(c.new n).right+(-15) by omega,b]
  refine ⟨?_,rfl⟩
  rw [a,←e,HeadSplit.parity,Bool.not_not]

theorem decision (n : Nat) :
    let t := c.beginTime n+c.time
    let j := c.center n
    let r := decide ((c.new n).a=(c.new n).b)
    Fields (run c.seed t) j c.x c.y c.z ∧ run c.seed t (j+17)=(!r) ∧
    Fields (run c.seed (t+10)) (j+10) (writeX c.x r) (writeY c.y r) c.z ∧
    run c.seed (t+10) (j+14)=r ∧
    run c.seed (t+14) (j+14)=(c.z ^^ select c.x c.y r) := by
  have p := c.positions.2.2.1
  have j : c.start+↑(c.offset n)+↑(ticks c.delay)=c.center n := by
    unfold time at p;unfold center;omega
  have h := c.replay n
  have m := h.arrival.load
  have w := h.write.values
  have f := h.result (by simp)
  rw [j,←run_add] at m
  rw [j,←run_add,←Nat.add_assoc _ (ticks c.delay),Bool.or_self,
    show c.center n+10+4=c.center n+14 by omega] at w
  rw [j,←run_add,←Nat.add_assoc _ (ticks c.delay)] at f
  dsimp only
  rw [(c.growth n).2.2.2.2.2]
  exact ⟨m.1,m.2,w.1,w.2,f⟩

theorem consumed (n : Nat) (u v : Bool) :
    let t := c.beginTime n+c.time
    let j := c.center n
    run (replace (run c.seed (t+10)) (j+10) u v) 4 (j+14) =
      read u v c.z (decide ((c.new n).a=(c.new n).b)) := by
  have p := c.positions.2.2.1
  have j : c.start+↑(c.offset n)+↑(ticks c.delay)=c.center n := by
    unfold time at p;unfold center;omega
  have y := (c.replay n).write.test u v
  rw [j,←run_add,←Nat.add_assoc _ (ticks c.delay),Bool.or_self,
    show c.center n+10+4=c.center n+14 by omega] at y
  dsimp only
  rw [(c.growth n).2.2.2.2.2]
  exact y

theorem switch_at_test (n : Nat) (p : Bool) :
    let j := c.center n
    let v := run c.seed (c.beginTime n+c.time)
    Fields (run (change v j p) 10) (j+10) (writeX c.x p) (writeY c.y p) c.z := by
  have w := c.positions.2.2.1
  have j : c.start+↑(c.offset n)+↑(ticks c.delay)=c.center n := by
    unfold time at w;unfold center;omega
  have y := (c.replay n).arrival.redirect p
  rw [j,←run_add] at y
  exact y

theorem switch_at_write (n : Nat) (h : (c.new n).a=(c.new n).b) (p : Bool) :
    let j := c.center n
    let v := HeadSplit.put (run c.seed (c.beginTime n)) ((c.new n).right-15) p
    run v c.time (j+17)=(!p) ∧
    Fields (run v (c.time+10)) (j+10) (writeX c.x p) (writeY c.y p) c.z := by
  obtain ⟨_,_,w,b,_⟩ := c.positions
  have d := (c.locations n).2.1
  have g : c.gap=0 := by
    have f := (c.growth n).2.2.2.2.2
    simp [h,equal] at f
    exact f
  unfold time at w
  unfold meet time at b
  have y := (c.replay n).redirect p
  rw [show c.start+↑(c.offset n)+17+2*↑(ticks c.delay)=(c.new n).right-15 by omega,
    show c.start+↑(c.offset n)+↑(ticks c.delay)=c.center n by unfold center;omega] at y
  exact y

end Rule30.HeadCompare.Case
