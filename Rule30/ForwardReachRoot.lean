import Rule30.ForwardReachEdit

/-!
A thirty-eight-cell initial program puts the Z destination of an
uninterrupted ForwardWall controller at exactly the transmitting
site. Its last operation before every positive epoch writes this
command while preserving the independently loaded Y.
-/
namespace Rule30.ForwardReach
open RingScan ForwardWall

def program (y q : Bool) : Tape := fun i =>
  if i≤37 then (launchWord y q).testBit (37-i) else false

def current (y q : Bool) : State := ⟨true,true,y,q,false,false⟩

def previous (y q : Bool) := (current y q).advance 7

structure Loaded (x : Tape) (r : Nat) (y q : Bool) : Prop where
  width : 37≤r
  front : Through x (program y q) 37

variable {x : Tape} {y q : Bool} {r n : Nat}

theorem program_edge (y q : Bool) : Edge (program y q) 37 := by
  constructor
  · cases y <;> cases q <;> decide +kernel
  intro i b
  rw [program,if_neg (by omega)]

theorem program_leads (y q : Bool) : Leading (program y q) 37 (launchWord y q) := by
  intro i _
  by_cases a : i≤37
  · rw [behind,if_pos a,program,if_pos (by omega),show 37-(37-i)=i by omega]
  have h : launchWord y q<2^38 := by cases y <;> cases q <;> decide +kernel
  have b : 2^38≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [behind,if_neg a,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h b)]

theorem program_source (y q : Bool) : Source (program y q) 37 q :=
  ⟨program_edge y q,_,program_leads y q,(launch_warm y q).2.1⟩

theorem program_ready (y q : Bool) : Ready (program y q) 37 q :=
  ⟨by decide,_,program_leads y q,launch_warm y q⟩

theorem program_loaded (y q : Bool) : Loaded (program y q) 37 y q :=
  ⟨Nat.le_refl _,fun _ _ => rfl⟩

theorem program_link (y q : Bool) (i n : Nat) (e : i<n) :
    Live (program y q) 37 n (link (program y q) 37 i) ∧
    (link (program y q) 37 i).command (base (program y q) 37 n)=q := by
  have h := program_source y q
  cases i with
  | zero =>
    obtain ⟨a,b⟩ := h.install (n:=0) (program_ready y q)
    exact ⟨a.later e,(a.command e).trans b⟩
  | succ i => exact h.retained (by omega) e

theorem Loaded.controller (a : Loaded x r y q) :
    Root x ∧ strip x 1=(current y q).word := by
  have b : Root (program y q) := by
    constructor <;> cases y <;> cases q <;> decide +kernel
  obtain ⟨u,v,w⟩ :=
    And.intro (a.front 0 (by decide)) (And.intro (a.front 1 (by decide)) (a.front 2 (by decide)))
  refine ⟨⟨u.trans b.high,v.trans (b.equal.trans w.symm)⟩,?_⟩
  rw [(a.front.short (show 1+9≤37 by decide)).word]
  cases y <;> cases q <;> decide +kernel

theorem Loaded.at_epoch (a : Loaded x r y q) (n : Nat) :
    Loaded (base x r n) r y q := by
  refine ⟨a.width,?_⟩
  intro i h
  exact (since x r (Nat.zero_le n) i (Nat.le_trans h a.width)).trans (a.front i h)

theorem Loaded.command (a : Loaded x r y q) : x 8=q := by
  rw [a.front 8 (by decide)]
  cases y <;> cases q <;> decide +kernel

theorem recent_write (y q : Bool) :
    (previous y q).address=true ∧ (previous y q).p.y=y ∧
    (previous y q).p.z=(!q) ∧ (previous y q).next=current y q := by
  cases y <;> cases q <;> decide +kernel

/-- A complete physical write, including the computed selector at tick two. -/
theorem Loaded.recent (a : Loaded x r y q) (n : Nat) :
    let t := epoch r (n+1)
    strip (steps x (t-8)) 1=(previous y q).word ∧
    (strip (steps x (t-8+2)) 1).h.a=false ∧
    strip (steps x t) 1=(previous y q).next.word ∧
    steps x t 8=q := by
  let t := epoch r (n+1)
  have h : 8≤t := by have := interval r n;unfold t;omega
  have c := (a.at_epoch (n+1)).controller
  have b : strip (steps x (t-8)) 1=(previous y q).word := by
    have g := (a.controller.1.all (t-8)).unbroken 64
    have z := g.law (Nat.le_refl _)
    rw [←steps_add,Word.every,show t-8+64=t+56 by omega,steps_add] at z
    have u := (a.controller.1.all t).unbroken 56
    rw [←z,u.law (Nat.le_refl _)]
    change (strip (base x r (n+1)) 1).after 56=_
    rw [c.2]
    exact State.schedule _ 7
  refine ⟨b,?_,?_,?_⟩
  · change (strip (steps x (t-8+2)) 1).h.a=false
    rw [steps_add,((a.controller.1.all (t-8)).unbroken 2).law (Nat.le_refl _),b,
      (State.physical _).1,(recent_write y q).1]
    rfl
  · rw [(recent_write y q).2.2.2]
    exact c.2
  · change base x r (n+1) 8=q
    exact (a.at_epoch (n+1)).command

end Rule30.ForwardReach
