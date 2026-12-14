import Rule30.Quad.GliderChoiceWait

/-! The ordinary, unedited execution. At the nominal start of
each station a timer remains to be counted down. When it reaches
zero, the address computed by the routing instruction selects
the write. The selected bit also determines the next delay. -/
namespace Rule30.Quad.Glider.Choice
open Ruler Packet
open Table (Stable Port)

def state (s : Stream) (q : Bool) : Nat → Bool
  | 0 => q
  | i+1 => choose (s i) (state s q i)

def count (s : Stream) (q : Bool) : Nat → Nat
  | 0 => 0
  | i+1 => count s q i+(!(state s q (i+1))).toNat

def stamp (s : Stream) (q : Bool) (i : Nat) := 7088*i+46*count s q i
def clock (i : Nat) := 7088*i+2114
def bus (j : Int) (i : Nat) := site j i-2753

theorem stamp_next (s : Stream) (q : Bool) (i : Nat) :
    stamp s q (i+1)=stamp s q i+cost (state s q (i+1)) := by
  unfold stamp cost
  rw [count]
  omega

theorem site_next (j : Int) (i : Nat) : site j (i+1)=site j i-9266 := by
  unfold site;omega

variable {x : Row} {j : Int} {s : Stream} {q p : Bool} {n : Nat}

theorem Machine.run (h : Machine x j q s) (i : Nat) :
    Stable x (site j i) (44+42*i) (stamp s q i) ∧
    Machine (frame x (stamp s q i)) (site j i) (state s q i) (drop s i) := by
  induction i with
  | zero =>
    refine ⟨fun k hk => by simp [stamp,count] at hk,?_⟩
    rw [show drop s 0=s by funext k;simp [drop]]
    simpa [stamp,count,state,site,origin] using h
  | succ i ih =>
    have z := (h.tape.more i).quiet ih.1 (by omega)
    obtain ⟨f,a⟩ := ih.2.step
    rw [stamp_next,site_next,add,state]
    have g := chain z f (by unfold stamp;omega)
    rw [drop_add,show drop s i 0=s i by simp [drop]] at a
    exact ⟨realign g (by omega),a⟩

theorem Machine.waiting (h : Machine x j q s) (i : Nat) :
    Tape (frame x (7088*i)) (site j i) 0 (drop s i) ∧
    Stable (frame x (7088*i)) (site j i) 44 (46*count s q i) := by
  have g := (h.run i).1
  constructor
  · have z := (h.tape.more i).wait (t:=7088*i)
      (fun k hk => g k (by unfold stamp;omega)) (by omega)
    exact z.align (by omega)
  intro k hk
  rw [←add,Table.line_eq (s:=44+42*i+(7088*i+k)) (by omega)]
  exact g _ (by unfold stamp;omega)

private theorem receive (h : Tape x j 0 s) (z : Stable x j 44 (46*n))
    (a : Port (frame x (46*n)) j q) :
    Pending (frame x 2114) (j-2753) (choose (s 0) q) n (drop s 1) := by
  have u := h.head
  have e := (h.wait z (by decide)).align (u:=0) (by omega)
  have g : Port (frame x (46*n)) (j-2753+2753) q := by rw [Int.sub_add_cancel];exact a
  obtain ⟨l,r⟩ := instruction (d:=s 0) e.head.front.read g
  rw [show j=j-2753+↑(Kind.mode (s 0)).width by rw [Kind.width];omega] at z
  have b : Stable x (j-2753) 0 (46*n+2114) :=
    chain (u.front.stable z (by decide)) l (by omega)
  have y : Stable x (j-5506+↑data.width) 0 2114 := by
    rw [data,Kind.width,show j-5506+↑(2753:Nat)=j-2753 by omega]
    exact fun k hk => b k (by omega)
  have f := u.memory.stable y (by decide)
  rw [show j-5506=j-9266+↑Kind.send.width by rw [Kind.width];omega] at f
  have d := u.send.stable f (by decide)
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · rw [show j-2753-2753=j-5506 by omega]
    exact (u.memory.wait y (by decide)).align (by decide)
  · rw [show j-2753-6513=j-9266 by omega]
    exact (u.send.wait f (by decide)).align (by decide)
  · rw [show j-2753-6513=j-9266 by omega]
    exact (h.tail.wait d (by decide)).align (by decide)
  · intro k hk
    rw [←add,Table.line_eq (s:=0+(2114+k)) (by omega)]
    exact b _ (by omega)
  rw [←add,Nat.add_comm 2114,add]
  exact r

theorem Machine.pending (h : Machine x j q s) (i : Nat) :
    Pending (frame x (clock i)) (bus j i) (state s q (i+1)) (count s q i) (drop s (i+1)) := by
  obtain ⟨u,z⟩ := h.waiting i
  have a := (h.run i).2.port
  rw [stamp,add] at a
  have f := receive u z a
  rw [drop_add,show drop s i 0=s i by simp [drop],←add] at f
  exact f

theorem Machine.visit (h : Machine x j q s) (i m : Nat) (e : m≤count s q i) :
    Probe (frame x (clock i+46*m)) (bus j i) (state s q (i+1)) (m==count s q i) := by
  rw [add]
  exact (h.pending i).visit e

theorem Machine.read (h : Machine x j q s) (i : Nat) :
    Read (frame x (stamp s q i+2114)) (bus j i) (state s q (i+1)) true false (drop s (i+1)) := by
  have g := (h.run i).2.stage.2
  rw [drop_add,show drop s i 0=s i by simp [drop],←add] at g
  exact g

end Rule30.Quad.Glider.Choice
