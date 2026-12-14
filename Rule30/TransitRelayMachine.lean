import Rule30.TransitRelayRank

/-!
A single fixed finite seed suffices for all gates and all registers.
The encoder selects a finite phase in the frame moving right by one
cell per tick. Ordinary Rule 30 then advances a complete row exactly.
-/
namespace Rule30.Transit.Relay
open Ruler (frame)

def seed := row 0x781830
def State.start (s : State) (g : Gate) := 256*s.rank g+(253-delay g)
def State.encode (s : State) (g : Gate) := frame seed (s.start g)
def State.result (s : State) (g : Gate) := frame (s.encode g) (delay g)

theorem seed.edge : Center.Edge seed 4 := by
  refine ⟨by decide,fun j lt => ?_⟩
  by_cases lo : j<0
  · simp [seed,row,show ¬0≤j by omega]
  rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega with rfl|rfl|rfl|rfl <;> decide

theorem seed.blank : Relay.blank seed := (row.panel _).top (by decide)

set_option maxRecDepth 3000 in
theorem seed.first : Merged (frame seed 253) ⟨false,false,false⟩ := by
  have h : Panel seed 0x781830 := row.panel _
  have a := h.after 253
  rw [show Packet.evolve 0x781830 253=common ⟨false,false,false⟩ by decide +kernel] at a
  exact a

namespace State
variable (s : State) (g : Gate)

theorem finite (j : Int) (out : j<4-2*(s.start g:Int) ∨ 22<j) :
    s.encode g j=false := by
  rcases out with lo|hi
  · exact (seed.edge.after (s.start g)).2 _ (by omega)
  exact West.blank (b:=22) seed.blank _ _ hi

theorem start_next : (s.next g).start g=s.start g+256 := by
  rw [start,start,rank_next]
  omega

theorem next_row : frame (s.encode g) 256=(s.next g).encode g := by
  rw [encode,encode,start_next,Ruler.add]

theorem forever (k : Nat) : frame (s.encode g) (256*k)=(s.iter g k).encode g := by
  induction k with
  | zero => rw [iter,Nat.mul_zero,Ruler.origin]
  | succ k ih => rw [Nat.mul_succ,Ruler.add,ih,next_row,iter]

theorem result_row : s.result g=frame seed (256*s.rank g+253) := by
  have := delay.bound g
  rw [result,encode,← Ruler.add,start,show 256*s.rank g+(253-delay g)+delay g=
    256*s.rank g+253 by omega]

theorem ready : Ready (s.encode g) g s.bits := by
  have base : Ready ((origin g).encode g) g (origin g).bits := by
    apply Ready.of_merge
    · change Merged ((origin g).result g) _
      rw [result_row,origin.rank]
      simp only [origin,Bits.cancel]
      exact seed.first
    exact fun j hi => (origin g).finite g j (.inr hi)
  have r (k : Nat) : Ready (((origin g).iter g k).encode g) g ((origin g).iter g k).bits := by
    induction k with
    | zero => exact base
    | succ k ih =>
      have a := ih.next
      rw [next_row] at a
      exact a
  have a := r (s.rank g)
  rw [s.appears] at a
  exact a

theorem gate :
    tag (s.encode g)=g ∧ inputs (s.encode g)=s.bits ∧
    inputs (s.result g)=s.out g ∧
    s.result g 0=(s.bits.t ^^ eval g s.bits.u s.bits.v) :=
  ⟨(s.ready g).tag,(s.ready g).read,(s.ready g).merge.read,
    congrArg Bits.t (s.ready g).merge.read⟩

theorem again : frame (s.result g) (256-delay g)=(s.next g).encode g := by
  have := delay.bound g
  rw [result,← Ruler.add,Nat.add_sub_of_le (by omega),next_row]

/-- Each entry is an actual point of the same row history.
The upper word survives the passage to every later gate. -/
theorem into (h : Gate) (le : delay h≤delay g) :
    frame (s.encode g) (delay g-delay h)=
      (State.mk ((s.out g).mix h) s.high).encode h := by
  have a : (State.mk ((s.out g).mix h) s.high).rank h=s.rank g := by
    simp only [rank,out,Bits.cancel]
  have := delay.bound g
  rw [encode,encode,← Ruler.add,start,start,a]
  apply congrArg (frame seed)
  omega

end State
end Rule30.Transit.Relay
