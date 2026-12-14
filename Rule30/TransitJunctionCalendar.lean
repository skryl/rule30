import Rule30.TransitJunctionMarker

/-!
The same finite low-precision read that supplies the current command
also identifies the observation dates of this macrostep. The entire
calendar repeats after 16 macrosteps. Neither a stopping deadline
nor a count of elapsed ticks enters the decoder.
-/
namespace Rule30.Transit.Junction
open Ruler Panel
open HeadContact (Train)

structure Dates where
  fetch : Nat
  issue : Nat
  handle : Nat
  answer : Nat
  deriving DecidableEq

variable {e : Train} {i : Nat}

namespace Site
variable (s : Site e i) (f : Test)

def dates (n : Nat) : Dates :=
  let a := day e i n
  ⟨s.loadAt f n-a,s.releaseAt f n-a,s.handleAt n-a,s.answerAt n-a⟩

private theorem up (m : Nat) :
    fetch s.v f (16+m)=e.spacing i*16+fetch s.v f m ∧
      send s.v f (16+m)=e.spacing i*16+send s.v f m := by
  have h : s.v.up.dates (upper s.v f (16+m)) (16+m)=s.v.up.dates (upper s.v f m) m := by
    simp only [Port.dates,Port.entry,Port.exitCode,Port.calibrate,Program.next,
      high_gate,high_op,repeated,Nat.add_mod_left]
  unfold fetch send Bridge.send Port.load Port.write
  rw [s.v.high.2.2.1,s.pace,Nat.mul_add,h]
  omega

private theorem down (m : Nat) :
    useAt s.v (16+m)=e.spacing i*16+useAt s.v m ∧
      reply s.v (16+m)=e.spacing i*16+reply s.v m := by
  have h := s.v.down.calendar _ (m+1) (lower_loop s.v)
  rw [s.v.low.2.2.1,s.pace,Nat.mul_one] at h
  unfold useAt reply
  rw [Nat.add_assoc 16]
  omega

theorem repeated (n : Nat) : s.dates f (16+n)=s.dates f n := by
  have d : day e i (16+n)=e.spacing i*16+day e i n := by
    rw [day,day,Nat.mul_add]
  rw [dates,dates,d,loadAt,loadAt,releaseAt,releaseAt,handleAt,handleAt,answerAt,answerAt,
    (s.up f _).1,(s.up f _).2,(s.down _).1,(s.down _).2]
  simp only [Nat.add_sub_add_left]

theorem fixed (n : Nat) : s.dates f (n%16)=s.dates f n := by
  have v (k : Nat) : s.dates f (16*k+n%16)=s.dates f (n%16) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,Nat.add_comm (16*k),Nat.add_assoc,repeated,ih]
  simpa only [Nat.div_add_mod] using (v (n/16)).symm

def choose (x : Row) := s.dates f ((train e i).count x 4)

theorem read (q : State) : s.choose f (encode e i f q)=s.dates f (q.rank f) := by
  rw [choose,encode,decode];exact s.fixed f _

theorem literal (q : State) :
    let x := encode e i f q
    let d := s.choose f x
    Panel.read (frame x d.fetch) (e.ray i+3)=q.u ∧
      frame x d.issue (e.ray i)=q.bit f ∧
      HeadContact.probe (frame x (day e i 1)) e.site (e.distance i)=q.bit f := by
  have v := s.machine f q
  dsimp only
  rw [s.read,advance]
  exact ⟨v.1,v.2.1,v.2.2.1⟩

end Site

theorem programmable (i : Nat) (hi : 1410050≤i) :
    ∃ sites : (g : Test) → Site (engine g) i,
      ∀ f q,
        let x := seed f i q
        let a := program x
        let d := (sites a).choose a x
        let j := (engine a).ray i
        read (frame x d.fetch) (j+3)=q.u ∧ frame x d.issue j=q.bit f ∧
          HeadContact.probe (frame x (clock i)) 0 ((engine a).distance i)=q.bit f := by
  let sites := fun g => Classical.choice (beyond (engine g) i hi)
  refine ⟨sites,fun f q => ?_⟩
  dsimp only
  rw [known,seed]
  have h := (sites f).literal f q
  dsimp only at h
  rw [time,Nat.mul_one] at h
  exact h

end Rule30.Transit.Junction
