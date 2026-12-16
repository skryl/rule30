import Rule30.DoubleRelayBobbinTrackHeddleTrioSocket

/-! Read all queue states, all heads and all writes on one actual orbit. The converse rules out extra returns on every intermediate raw tick. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Trio
open Hold (Safe field width seed)
open Center.Reverse (word)
open CTS (Config Program)
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {x : Row} {b : Bool}

def tick (i : Nat) := 11*(i/3)+3*(i%3)
def site (i : Nat) : Int := if i%3=0 then 2 else if i%3=1 then 0 else 3
def bitAt (x : Row) (i : Nat) := run x (tick i) (site i)

theorem increasing {i j : Nat} (l : i<j) : tick i<tick j := by unfold tick;omega

theorem read (h : Safe x b) (k : Nat) :
    decode (run x (tick k))=some (state b k) := by
  obtain ⟨n,rfl|rfl|rfl⟩ := split k
  · rw [cycle,show tick (3*n)=11*n by unfold tick;omega]
    exact (block (h.cycle n)).1
  · rw [middle,show tick (3*n+1)=11*n+3 by unfold tick;omega,run_add]
    exact (block (h.cycle n)).2.1
  rw [endStep,show tick (3*n+2)=11*n+6 by unfold tick;omega,run_add]
  exact (block (h.cycle n)).2.2

theorem every (h : Safe x b) (t : Nat) (q : Config program) :
    decode (run x t)=some q ↔ ∃k,t=tick k ∧ q=state b k := by
  constructor
  · intro a
    have d : ∃k,t=tick k := by
      obtain ⟨p,r,s⟩ := markers h.1 t
      by_cases u : phase (run x t)=6
      · have := p.mp u
        exact ⟨3*(t/11),by unfold tick;omega⟩
      by_cases v : phase (run x t)=11
      · have := r.mp v
        exact ⟨3*(t/11)+1,by unfold tick;omega⟩
      by_cases w : phase (run x t)=7
      · have := s.mp w
        exact ⟨3*(t/11)+2,by unfold tick;omega⟩
      simp [decode,u,v,w] at a
    obtain ⟨k,rfl⟩ := d
    exact ⟨k,rfl,Option.some.inj (a.symm.trans (read h k))⟩
  rintro ⟨k,rfl,rfl⟩
  exact read h k

theorem receive (h : Safe x b) (k : Nat) : bitAt x k=head b k := by
  unfold bitAt
  obtain ⟨n,rfl|rfl|rfl⟩ := split k
  · rw [(front b n).1,show tick (3*n)=11*n by unfold tick;omega,
      show site (3*n)=2 by simp [site]]
    exact (h.cycle n).result.1
  · rw [(front b n).2.1,show tick (3*n+1)=11*n+3 by unfold tick;omega,
      show site (3*n+1)=0 by simp [site,show (3*n+1)%3=1 by omega],run_add]
    exact (pins (h.cycle n)).2.2.1
  rw [(front b n).2.2,show tick (3*n+2)=11*n+6 by unfold tick;omega,
    show site (3*n+2)=3 by simp [site,show (3*n+2)%3=2 by omega],run_add]
  exact (pins (h.cycle n)).2.2.2.2.2.1

theorem fifo (h : Safe x b) (n : Nat) :
    written b (3*n) ++ written b (3*n+1) ++ written b (3*n+2) =
      [bitAt x (3*n+2),bitAt x (3*(n+1)),bitAt x (3*(n+1)+1)] := by
  simp only [receive h,stream]

/-- The generated head determines whether the first or the third command
writes 01. In either case the middle command writes 1. -/
theorem dispatch (h : Safe x b) (n : Nat) :
    (if bitAt x (3*n) then [false,true] else []) ++
    (if bitAt x (3*n+1) then [true] else []) ++
    (if bitAt x (3*n+2) then [false,true] else []) =
      [bitAt x (3*n+2),bitAt x (3*(n+1)),bitAt x (3*(n+1)+1)] := by
  rw [←fifo h]
  unfold written
  simp only [receive h,cycle,middle,endStep]
  cases b <;> rfl

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Trio
