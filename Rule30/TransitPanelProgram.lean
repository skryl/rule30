import Rule30.TransitPanelReturn

/-!
The requested operations can be an arbitrary periodic script. At
most sixteen repetitions of one script suffice for all dates to
repeat. They are computed before choosing any of the data bits.
-/
namespace Rule30.Transit.Panel

theorem Gate.start (g : Gate) : Gate.id.follow g=g := by
  simp [follow,id]

theorem Gate.stop (g : Gate) : g.follow Gate.id=g := by
  simp [follow,id]

theorem Gate.assoc (f g h : Gate) : (f.follow g).follow h=f.follow (g.follow h) := by
  simp only [follow,Bool.xor_assoc]

theorem Gate.eight (f : Gate) :
    let g := f.follow f
    let h := g.follow g
    h.follow h=Gate.id := by
  simp [follow,id]

structure Command where
  op : Gate
  probe : Test

structure Program where
  initial : Gate
  command : Nat → Command

instance : CoeFun Program (fun _ => Nat → Command) where coe g := g.command

def accumulated (g : Program) : Nat → Gate
  | 0 => Gate.id
  | n+1 => (accumulated g n).follow (g n).op

def Program.state (g : Program) (n : Nat) := g.initial.follow (accumulated g n)

theorem Program.first (g : Program) : g.state 0=g.initial := by
  rw [state,accumulated,Gate.stop]

theorem Program.next (g : Program) (n : Nat) : g.state (n+1)=(g.state n).follow (g n).op := by
  rw [state,state,accumulated,Gate.assoc]

def Loop (g : Program) (m : Nat) := ∀ n, g (m+n)=g n

namespace Loop
variable {g : Program} {m : Nat}

theorem twice (h : Loop g m) : Loop g (m+m) := by
  intro n
  rw [Nat.add_assoc,h,h]

theorem steps (h : Loop g m) (n : Nat) :
    accumulated g (m+n)=(accumulated g m).follow (accumulated g n) := by
  induction n with
  | zero => rw [Nat.add_zero,accumulated,Gate.stop]
  | succ n ih => rw [← Nat.add_assoc,accumulated,accumulated,ih,h,Gate.assoc]

theorem eight (h : Loop g m) : Loop g (8*m) := by
  rw [show 8*m=m+m+(m+m)+(m+m+(m+m)) by omega]
  exact h.twice.twice.twice

theorem whole (h : Loop g m) : accumulated g (8*m)=Gate.id := by
  rw [show 8*m=m+m+(m+m)+(m+m+(m+m)) by omega,h.twice.twice.steps,h.twice.steps,h.steps]
  exact Gate.eight _

theorem sixteen (h : Loop g m) : Loop g (16*m) := by
  rw [show 16*m=8*m+8*m by omega];exact h.eight.twice

theorem again (h : Loop g m) (n : Nat) : accumulated g (16*m+n)=accumulated g n := by
  rw [show 16*m+n=8*m+(8*m+n) by omega,h.eight.steps,h.eight.steps,h.whole,
    Gate.start,Gate.start]

end Loop

structure Dates where
  load : Nat
  write : Nat
  sense : Nat
  deriving DecidableEq

def Dates.Ordered (d : Dates) := d.load<Packed.cut ∧ Packed.cut≤d.write ∧
  d.write<Packed.finish ∧ Packed.finish≤d.sense ∧ d.sense<Packed.ticks

def Code.test (q : Code) (g : Test) : Test := fun a b => g (a ^^ q.a) (b ^^ q.b a)

theorem Code.tested (q : Code) (g : Test) (s : Cells) :
    q.test g s.a s.b=g (q.act s).a (q.act s).b := rfl

namespace Port
variable (s : Port) (g : Program)

def entry (n : Nat) := s.calibrate (g.state n) n
def exitCode (n : Nat) := s.calibrate (g.state (n+1)) n

def dates (n : Nat) : Dates :=
  let v := (s.exitCode g n).late s.r
  ⟨(s.entry g n).early s.r,v,checkAt ((s.entry g n).test (g n).probe) s.r v⟩

theorem schedule (n : Nat) : (s.dates g n).Ordered := by
  have hr := s.driven.1
  have a := (s.entry g n).first hr
  have b := (s.exitCode g n).last hr
  have c := checkAt.bounds ((s.entry g n).test (g n).probe) ((s.exitCode g n).late s.r) hr
  exact ⟨a.2.1,b.1,b.2.1,c.1,c.2⟩

theorem cyclic {m : Nat} (h : Loop g m) (n : Nat) :
    s.dates g (16*m+n)=s.dates g n := by
  simp only [dates,entry,exitCode,calibrate,Program.state,Nat.add_assoc,h.again,h.sixteen n,Nat.mul_add_mod_self_left]

end Port
end Rule30.Transit.Panel
