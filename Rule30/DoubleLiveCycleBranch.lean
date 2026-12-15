import Rule30.DoubleLiveCycleWalk
import Rule30.DoubleLiveTransferEditCore

/-!
The handoff on the physical orbit. The final Y sensor, the state
reported 57 ticks later, the stationary word and the moving window
are all identified. Flipping just that sensor changes the handoff
test on either branch. The moving computation is prepared in both
cases and is causally independent of this edit.
-/
namespace Rule30.Two.LiveCycle
open Rotor.Front.Pair.Compass.Growth.Counter
open Double.Live

def test (i j : Nat) := run (install i j) (64*Transfer.last i j+2)
def port (i j : Nat) := run (install i j) (delay i j)
def changed (i j : Nat) := run (Transfer.flip (test i j)) 57
def edge (i j : Nat) := origin (i+j)+↑(delay i j)
def enabled (x : Row) := Transfer.control x=.grow

theorem at_test (i j : Nat) :
    Front ⟨.back (Transfer.odd (i+j)),i+j,0⟩ (test i j) := by
  apply Front.carry (incoming i j) (Transfer.initial i j)
  have g := Transfer.Rel.back i j (i+j) (Nat.le_refl _)
  rw [Nat.sub_self,Transfer.launch,← run_add] at g
  exact g

theorem operand (i j : Nat) :
    let b := Transfer.odd (i+j)
    Transfer.control (test i j)=.back b ∧ test i j (-121)=b ∧
      Transfer.cue (test i j)=(if b then .grow else .stop,57) := by
  have h := at_test i j
  have e : test i j (-121)=(Transfer.odd (i+j) ^^ decide (0<0)) := h.test
  rw [show decide (0<0)=false by decide,Bool.xor_false] at e
  refine ⟨h.label,e,?_⟩
  rw [Transfer.cue,h.label,e]
  cases Transfer.odd (i+j) <;> rfl

theorem arrived (i j : Nat) : run (test i j) 57=port i j := by
  rw [test,← run_add,port,delay,show 64*Transfer.last i j+2+57=64*Transfer.last i j+59
    by omega]

theorem terminal (i j : Nat) :
    Transfer.control (port i j)=(if Transfer.odd (i+j) then .grow else .stop) := by
  have h := (at_test i j).advance (by simp) (by simp [early,entry,stopped,program])
  dsimp only at h
  rw [(operand i j).2.2,step,Transfer.program] at h
  rw [← arrived]
  exact h.2.1.label

theorem choice (i j : Nat) :
    (enabled (port i j) ↔ (i+j)%2=1) ∧
    ((detector false).fires (port i j) ↔ ¬ enabled (port i j)) := by
  have a : enabled (port i j) ↔ (i+j)%2=1 := by
    simp [enabled,terminal,Transfer.odd]
  refine ⟨a,?_⟩
  rw [a,port,fires];omega

/-- The moving register values at handoff come from the suffix.
The same window is present on halting inputs. -/
theorem launch (i j : Nat) :
    late (Stop.read (layout (i+j)) (view (port i j) (edge i j)))=⟨.drain,i+j,0⟩ := by
  rw [port,edge,(waiting i j).live.1,start_report]
  rfl

/-- Every later transfer cycle is present on the continuing path.
The opposite zero-test instruction begins after another three periods. -/
theorem cycles (i j : Nat) (h : enabled (port i j)) (k : Nat) :
    let n := i+j
    let q := layout n
    let a := index n (delay i j)+k
    let d := q.period 0*(4*k)
    let x := run (port i j) d
    let r := edge i j+↑d
    Ring n (start n a) x r ∧
      Ring n (.move (a+1) false (q.start 0)) (run x (q.period 0*3)) (r+↑(q.period 0*3)) ∧
      iterateSource (step program) ⟨.drain,n,0⟩ ((4*n+2)*k)=⟨.drain,n,0⟩ ∧
      Quiet x := by
  have b := (choice i j).1.mp h
  obtain ⟨g,p⟩ := (waiting i j).repeated b k
  refine ⟨g,(g.opposite b).1,p,?_⟩
  have q : Quiet (install i j) := by intro t;rw [fires];omega
  exact (q.after _).after _

private def finalLine (b : Bool) : Train := fun k =>
  level (fun n => if n=0 then !b else b) (fun n => decide (n=0)) (2+k)

private theorem final_agrees (i j k : Nat) (l : k≤159) :
    level (drop (Transfer.first i j) (Transfer.last i j))
      (drop (Transfer.second i j) (Transfer.last i j)) (2+k)=
      finalLine (Transfer.odd (i+j)) k := by
  rcases show (2+k)/64=0 ∨ (2+k)/64=1 ∨ (2+k)/64=2 by omega with u|u|u
  · simp only [finalLine,level,u,drop,Nat.add_zero,Transfer.second_at,Transfer.last,
      Transfer.clock i j (i+j) (by omega),decide_eq_true (Nat.le_refl _)]
    rfl
  · have a : Transfer.first i j (Transfer.last i j+1)=Transfer.odd (i+j) := by
      rw [Transfer.last,Nat.add_assoc (i+2),Transfer.clock _ _ _ (by omega),
        Transfer.odd_next,Bool.not_not]
    simp only [finalLine,level,u,drop,a,Transfer.second_at,
      decide_eq_false (show ¬Transfer.last i j+1≤Transfer.last i j by omega)]
    rfl
  rw [finalLine,level_high _ _ (by omega) (by omega),level_high _ _ (by omega) (by omega)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
private theorem table : ∀ a b : Bool,
    Transfer.select a (Transfer.image (finalLine b) 159 57 66)
      (Transfer.image (finalLine b) 159 57 67) (Transfer.image (finalLine b) 159 57 95)=
    (if b then .addX true else .grow) := by decide +kernel

theorem edited (i j : Nat) : Transfer.control (changed i j)=
    (if Transfer.odd (i+j) then .addX true else .grow) := by
  have h := (incoming i j).after (Transfer.last i j)
  have v (k : Nat) (l : 57≤k) (a : k≤95) :
      changed i j (-↑k)=Transfer.image (finalLine (Transfer.odd (i+j))) 159 57 k := by
    rw [changed,test,run_add]
    exact Transfer.echo h 2 57 k 159 (by decide) (by omega) (.inl l) _ (final_agrees i j)
  rw [Transfer.control,show (-66:Int)= -↑(66:Nat) by rfl,v _ (by decide) (by decide),
    show (-67:Int)= -↑(67:Nat) by rfl,v _ (by decide) (by decide),
    show (-95:Int)= -↑(95:Nat) by rfl,v _ (by decide) (by decide),table]

theorem changed_bit (i j : Nat) :
    (enabled (changed i j) ↔ ¬enabled (port i j)) ∧
    Rightmost (changed i j) (port i j) (-64) := by
  constructor
  · rw [enabled,enabled,edited,terminal]
    cases Transfer.odd (i+j) <;> decide
  rw [← arrived]
  exact (Transfer.flipped _).after 57

theorem suppressed (i j : Nat) (h : ¬enabled (port i j)) :
    (detector false).fires (port i j) ∧ ¬(detector false).fires (changed i j) := by
  have a := (choice i j).2.mpr h
  refine ⟨a,?_⟩
  intro b
  have w := (detector_probe b).2.2.2.trans (detector_probe a).2.2.2.symm
  exact (changed_bit i j).2.1 w

theorem independent (i j : Nat) :
    Ring (i+j) (start (i+j) (index (i+j) (delay i j))) (changed i j) (edge i j) := by
  have h := waiting i j
  refine ⟨h.valid,?_⟩
  intro k l
  have a : (edge i j)+k> -64 := by
    rw [aux] at l
    unfold edge origin
    omega
  exact ((changed_bit i j).2.2 _ a).trans (h.matchAt k l)

end Rule30.Two.LiveCycle
