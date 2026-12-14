import Rule30.TransitRippleReuse

/-!
At any selected level the incoming bit, the next literal bit and
the unbounded higher quotient are independently loadable. Every
such triple occurs in a single trajectory. At each visit the two
outputs choose whether the whole quotient is incremented or held.
-/
namespace Rule30.Transit.Ripple
open Ruler (frame)
open HeadContact (Train)

def rank (b c : Bool) (u : Nat) := 4*u+2*(!c).toNat+b.toNat+1
def load (q : Low) (i : Nat) (b c : Bool) (u : Nat) : State :=
  ⟨q.root,2^i*rank b c u-1⟩

variable (q : Low) (i : Nat) (b c : Bool) (u : Nat)

theorem rank.pos : 0<rank b c u := Nat.succ_pos _

theorem rank.data (e : Train) :
    Level.command e i (rank b c u)=b ∧ Level.target e i (rank b c u)=c := by
  have z : Level.odd (2*u)=false := by simp [Level.odd]
  have a : Level.odd (2*u+1)=true := by rw [Level.odd.next,z];rfl
  cases b <;> cases c
  · rw [show rank false false u=2*(2*u+1)+1 by simp [rank];omega,
      (Level.hold e i _).1,Level.target.odd,a]
    decide
  · rw [show rank false true u=2*(2*u)+1 by simp [rank];omega,
      (Level.hold e i _).1,Level.target.odd,z]
    decide
  · rw [show rank true false u=2*(2*(u+1)) by simp [rank];omega,
      (Level.pass e i _).1,Level.target.even]
    simp [Level.odd]
  rw [show rank true true u=2*(2*u+1) by simp [rank];omega,
    (Level.pass e i _).1,Level.target.even,a]
  decide

theorem load.exact : (load q i b c u).y+1=2^i*rank b c u :=
  Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos _) (rank.pos ..))

theorem load.row :
    (load q i b c u).encode=Level.launch (load q i b c u).q.rail i (rank b c u) := by
  rw [(load q i b c u).aligned q.live,Train.install,load.exact,Level.launch]

theorem load.high : (load q i b c u).y/2^(i+2)=u := by
  have h := load.exact q i b c u
  have f := Nat.div_eq_of_eq_mul_right (Nat.two_pow_pos _) h
  rw [Nat.succ_div_of_dvd (show 2^i∣(load q i b c u).y+1 from ⟨_,h⟩),rank] at f
  rw [Nat.pow_add,← Nat.div_div_eq_div_mul]
  cases b <;> cases c <;> simp at f <;> omega

theorem load.data :
    let x := (load q i b c u).encode
    visit x i=true ∧ written x i=b ∧ raw x i=c := by
  let s := load q i b c u
  have v : visit s.encode i=true := (s.visited i).mpr ⟨q.live,⟨_,load.exact ..⟩⟩
  refine ⟨v,?_⟩
  change written s.encode i=b ∧ raw s.encode i=c
  simp only [written,raw,s.ready.observe]
  have e : s.encode=Level.launch s.q.rail i (rank b c u) := load.row ..
  rw [e]
  have h := rank.data i b c u s.q.rail
  rw [Level.target.cell] at h
  exact h

/-- The reader uses only the actual row, including its first
crossing output and the same literal target input on every visit. -/
theorem State.branch (s : State) (v : visit s.encode i=true) :
    visit s.encode (i+2)=
      (written s.encode i && (raw s.encode i ^^ written s.encode i)) := by
  obtain ⟨k,_,d,e⟩ := s.access i v
  have on := ((s.visited i).mp v).1
  apply Bool.eq_iff_iff.mpr
  rw [s.visited,and_iff_right on,d]
  simp only [written,raw,s.ready.observe]
  rw [e]
  have a := Level.onward s.q.rail i k
  rw [Level.accesses,Level.launch,s.q.rail.scheduled,Level.update,Level.target.cell] at a
  rw [Bool.and_eq_true]
  exact a

theorem load.compute :
    let s := load q i b c u
    let z := frame s.encode (128*period i)
    test z i=b ∧ raw z i=(c ^^ b) ∧
    s.next.y/2^(i+2)=u+(b && (c ^^ b)).toNat := by
  let s := load q i b c u
  obtain ⟨v,x,y⟩ := load.data q i b c u
  have r := s.reuse i v
  dsimp only at r ⊢
  rw [r.2.1,r.2.2,s.suffix,s.branch i v,load.high,x,y]
  exact ⟨rfl,rfl,rfl⟩

end Rule30.Transit.Ripple
