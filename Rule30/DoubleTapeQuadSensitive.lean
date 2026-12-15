import Rule30.DoubleTapeQuadTransfer

/-!
The transfer is sensitive to any one of the three X writes in
any byte of the operand two. All Y literals and all future loops
remain present, at their original ticks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Arithmetic
open Two.Feedback
open Five.Triple (Kind Stage)
open Five.PairLatch (value)
set_option Elab.async false

namespace Channel

variable {p : Stream} {n i j k t : Nat} {x : Row} {c : Channel p n}
  {u : Bank} {v w : List Bool} {b : Bool}

def instant (c : Channel p n) (j k : Nat) (r : Stage) :=
  c.span*j+c.delay+Alter.date (decide (j=0)) k r
def changed (c : Channel p n) (x : Row) (j k : Nat) (r : Stage) :=
  Alter.changed (c.rows x j) (decide (j=0)) k r
def challenge (c : Channel p n) (x : Row) (j k : Nat) (r : Stage) (t : Nat) :=
  if t<c.instant j k r then run x t else run (c.changed x j k r) (t-c.instant j k r)

theorem one (c : Channel p n) (x : Row) (j k : Nat) (r : Stage) (a : Int) :
    c.changed x j k r a≠run x (c.instant j k r) a ↔ a=Alter.site (decide (j=0)) k r := by
  rw [instant,Rule30.run_add]
  exact Alter.one _ _ _ _ _

theorem flow (c : Channel p n) (x : Row) (r : Stage) (le : c.instant j k r≤t) (a : Nat) :
    run (c.challenge x j k r t) a=c.challenge x j k r (t+a) := by
  rw [challenge,challenge,if_neg (by omega),if_neg (by omega),←run_add]
  rw [show t-c.instant j k r+a=t+a-c.instant j k r by omega]

theorem stop (c : Channel p n) (j k : Nat) (r : Stage) (lt : k<8) :
    c.instant j k r<c.span*(j+1) ∧ c.span*(j+1)-c.instant j k r=
      9170-Alter.date (decide (j=0)) k r := by
  have e := Alter.bounds (decide (j=0)) k r lt
  rw [instant,Nat.mul_succ,span]
  omega

theorem Ready.cut (h : c.Ready i x 3) (g : Fits p i u .initial)
    (room : i+u.n≤n) (two : u.amount=2) (lt : j<u.n)
    (e : (u.bytes j).bits=v++b::w) (r : Stage) :
    let a := c.challenge x j v.length r (c.span*(j+1))
    c.Ready (i+(j+1)) a 0 ∨ c.Ready (i+(j+1)) a 3 := by
  have bnd : v.length<8 := by
    have z := (u.bytes j).width
    rw [e,List.length_append,List.length_cons] at z
    omega
  obtain ⟨l,s⟩ := h.walk g room (Nat.le_of_lt lt)
  obtain ⟨d,f⟩ := c.issue (show i+j<n by omega) l s
  have k : Bank.mode .initial j=Alter.kind (decide (j=0)) := by simp [Bank.mode,Alter.kind]
  rw [g _ lt,Bank.script,k] at d
  rw [two_state two lt] at f
  have m : value (u.bytes j).bits=Five.Triple.Edit.expected (Alter.stage (decide (j=0))) := by
    rw [(low_two two lt).2]
    by_cases z : j=0 <;> simp [z] <;> rfl
  obtain ⟨a,t⟩ := Alter.reroute (u:=u.bytes j) d f m e r
  obtain ⟨earlier,delay⟩ := c.stop j v.length r bnd
  dsimp only
  rw [challenge,if_neg (by omega),delay,changed,rows,Bank.rows,Rule30.run_add]
  rcases t with t|t
  · exact Or.inl ⟨a,t⟩
  exact Or.inr ⟨a,t⟩

theorem Ready.altered (h : c.Ready i x 3) (g : Fits p i u .initial)
    (room : i+u.n≤n) (two : u.amount=2) (lt : j<u.n)
    (e : (u.bytes j).bits=v++b::w) (r : Stage) :
    let alt := c.challenge x j v.length r
    ∃ q, (q=0 ∨ q=3) ∧
      c.Ready (i+(j+1)) (alt (c.span*(j+1))) q ∧
      c.Ready (i+u.n) (alt (c.time u)) q := by
  let alt := c.challenge x j v.length r
  have bnd : v.length<8 := by
    have z := (u.bytes j).width
    rw [e,List.length_append,List.length_cons] at z
    omega
  have start := (c.stop j v.length r bnd).1
  have go (q : State) (a : c.Ready (i+(j+1)) (alt (c.span*(j+1))) q) :
      c.Ready (i+u.n) (alt (c.time u)) q := by
    have m := after a g room two (show j+1+(u.n-(j+1))≤u.n by omega)
    rw [Nat.add_sub_of_le lt] at m
    unfold alt at m
    rw [flow _ _ _ (Nat.le_of_lt start),←Nat.mul_add,Nat.add_sub_of_le lt] at m
    exact m
  rcases h.cut g room two lt e r with z|z
  · exact ⟨0,Or.inl rfl,z,go _ z⟩
  exact ⟨3,Or.inr rfl,z,go _ z⟩

end Channel

namespace Job

variable {p : Stream} {n i j : Nat} {x : Row} {c : Channel p n}
  {u : Job} {v w : List Bool} {b : Bool}

theorem altered (h : c.Ready i x 3) (g : u.Prepared p n i)
    (two : u.x.amount=2) (lt : j<u.x.n)
    (e : (u.x.bytes j).bits=v++b::w) (r : Stage) :
    let alt := c.challenge x j v.length r
    let z := alt (c.time u.x)
    ∃ q, (q=0 ∨ q=3) ∧
      c.Ready (i+(j+1)) (alt (c.span*(j+1))) q ∧
      c.Ready (i+u.x.n) z q ∧ u.y.trace .relay (c.rows z) q u.y.n ∧
      c.Ready (i+u.n) (alt (u.delay c)) (u.y.next .relay q) := by
  have room := g.1
  rw [Job.n] at room
  obtain ⟨q,a,k,m⟩ := h.altered g.2.1 (by omega) two lt e r
  obtain ⟨z,f⟩ := m.send g.2.2 (by omega)
  have bnd : v.length<8 := by
    have y := (u.x.bytes j).width
    rw [e,List.length_append,List.length_cons] at y
    omega
  have early := (c.stop j v.length r bnd).1
  have l := Nat.mul_le_mul_left c.span (show j+1≤u.x.n from lt)
  rw [c.flow _ _ (show c.instant j v.length r≤c.time u.x by unfold Channel.time;omega),
    Nat.add_assoc] at f
  exact ⟨q,a,k,m,z,f⟩

private theorem cancel {q : State} {m a : Nat} (large : 3<m)
    (e : (a+(2:State).val)%m=(a+q.val)%m) : q=2 := by
  have b : a%m≤m := Nat.le_of_lt (Nat.mod_lt _ (by omega))
  have k := congrArg (fun z => (m-a%m+z)%m) e
  dsimp only at k
  rw [Nat.add_mod_mod,Nat.add_mod_mod,←Nat.add_assoc,←Nat.add_assoc,
    ←Nat.mod_add_mod (m-a%m+a),←Nat.mod_add_mod (m-a%m+a),
    ←Nat.add_mod_mod (m-a%m) a m,Nat.sub_add_cancel b,Nat.mod_self,
    Nat.zero_add,Nat.zero_add,Nat.mod_eq_of_lt (by rw [show (2:State).val=2 by rfl];omega),
    Nat.mod_eq_of_lt (by omega)] at k
  exact Fin.ext k.symm

theorem sensitive (h : c.Ready i x 3) (g : u.Prepared p n i)
    (two : u.x.amount=2) (lt : j<u.x.n)
    (e : (u.x.bytes j).bits=v++b::w) (r : Stage) :
    let z := run x (c.time u.x)
    let alt := c.challenge x j v.length r
    let y := alt (c.time u.x)
    Quad.read z=2 ∧ (Quad.read y=0 ∨ Quad.read y=3) ∧
    u.y.word .relay (c.rows z) Kind.source=u.y.word .relay (c.rows y) Kind.source ∧
    u.y.word .relay (c.rows z) Kind.third≠u.y.word .relay (c.rows y) Kind.third ∧
    (u.y.amount=1 → Quad.read (run x (u.delay c))=2 ∧
      Quad.read (alt (u.delay c))≠2) := by
  obtain ⟨q,a,_,m,k,f⟩ := altered h g two lt e r
  have z := (execute h g).1
  have req : u.request 3=2 := by
    rw [Fin.ext_iff,request,u.x.initial,two];rfl
  have s := z.right
  rw [req] at s
  dsimp only
  rw [z.middle.readout,req,m.2.readout,z.final.readout,f.2.readout]
  refine ⟨rfl,a,(Bank.words s).1.trans (Bank.words k).1.symm,?_,?_⟩
  · intro eq
    have d := Bank.charged s
    have b := Bank.charged k
    rw [eq] at d
    have large : 3<u.y.modulus := Five.Triple.wide _ u.y.bound
    have t := cancel large (d.trans b.symm)
    rcases a with rfl|rfl <;> contradiction
  intro one
  rw [result,req,Fin.ext_iff,u.y.relay,one,Ne,Fin.ext_iff,u.y.relay,one]
  rcases a with rfl|rfl <;> decide

end Job
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Arithmetic
