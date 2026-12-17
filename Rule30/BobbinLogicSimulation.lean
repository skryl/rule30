import Rule30.BobbinLogicMarker

/-! Consequences for intrinsic milestones. A direct block simulation
with finitely many formats cannot have a fixed sweep cost per source
command. The same obstruction holds for a fixed cost in individual
high pops or arbitrary raw five-rule commands, by a different proof. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Block
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false

abbrev Form := {d : Layout // d.distinct}
abbrev Source := CTS.Config Fixed.source

/-- The relation may retain arbitrary extra restrictions. At each
milestone the ordered high residues must realize one of a finite
set of direct, distinguishable bit encodings. -/
structure Milestones where
  formats : List Form
  rel : Source → State → Prop
  init : ∀v,∃s,rel (CTS.initial Fixed.source (Weave.input v)) s
  format : ∀x s,rel x s → ∃d∈formats,s=d.val.load x.tape

def Advances (M : Milestones) (cost : Nat) (move : State → State → Nat → Prop) :=
  ∀x s,M.rel x s → ¬CTS.halted x →
    ∃t k,k≤cost ∧ move s t k ∧ M.rel (CTS.next x) t

private theorem run {M : Milestones} {cost : Nat} {move : State → State → Nat → Prop}
    (start : ∀s,move s s 0)
    (trans : ∀s t u i j,move s t i → move t u j → move s u (i+j))
    (step : Advances M cost move) (n : Nat) (x : Source) (s : State) (a : M.rel x s) :
    ∃t k,k≤cost*n ∧ move s t k ∧ M.rel (iterateSource CTS.next x n) t := by
  induction n generalizing x s with
  | zero => exact ⟨s,0,Nat.zero_le _,start s,a⟩
  | succ n ih =>
    have go : ∃t k,k≤cost ∧ move s t k ∧ M.rel (CTS.next x) t := by
      by_cases e : CTS.halted x
      · have f : CTS.next x=x := by rw [CTS.next,e]
        exact ⟨s,0,Nat.zero_le _,start s,by rw [f];exact a⟩
      exact step x s a e
    obtain ⟨t,i,l,p,r⟩ := go
    obtain ⟨u,j,b,q,w⟩ := ih _ _ r
    exact ⟨u,i+j,by rw [Nat.mul_succ];omega,trans _ _ _ _ _ p q,w⟩

def Sweeps (s t : State) (k : Nat) := turns s k=t

/-- No constant allowance of full FIFO sweeps per eight-rule command,
even if a classifier can choose a different endpoint format each time. -/
theorem noSweeps (M : Milestones) (cost : Nat) : ¬Advances M cost Sweeps := by
  intro step
  let ds := pairs M.formats M.formats
  let f (d : Form × Form) : Change := ⟨d.1.val,d.2.val,d.2.property⟩
  obtain ⟨n,_,bad⟩ := noLinear ds.length 0 cost
  obtain ⟨v,_,miss⟩ := bad (ds.map f) (by simp)
  obtain ⟨s,a⟩ := M.init v
  obtain ⟨t,k,l,e,b⟩ := run (fun _ => rfl)
    (fun s t u i j h g => by rw [Sweeps,turns.add,h];exact g)
    step (8*n) _ _ a
  obtain ⟨p,r,h⟩ := M.format _ _ a
  obtain ⟨q,z,g⟩ := M.format _ _ b
  apply miss
  refine ⟨f (p,q),List.mem_map.mpr ⟨(p,q),pairs.mem.mpr ⟨r,z⟩,rfl⟩,
    k,by omega,?_⟩
  rw [h,g] at e
  exact congrArg State.ones e

def Pops (s t : State) (k : Nat) := Shift s.ones t.ones k

private theorem ceiling {α : Type} (f : α → Nat) (xs : List α) :
    ∃n,∀x∈xs,f x<n := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨n,r⟩ := ih
    refine ⟨n+f x+1,?_⟩
    intro y h
    rcases List.mem_cons.mp h with rfl|l
    · omega
    have := r y l
    omega

/-- All formats fail simultaneously on a single reachable phase-four
burst. Its length in source commands is fixed before the waiting bound
is chosen. Only the following run of identical letters must grow. -/
theorem slow (ds : List Form) :
    ∃n,0<n ∧ ∀budget,∃m,∀p∈ds,∀q∈ds,∀k,k≤budget →
      ¬Pops (p.val.load (Burst.start Fixed.P n m).tape)
        (q.val.load (Burst.stop Fixed.P n m).tape) k := by
  obtain ⟨n,h⟩ := ceiling (fun p : Form => p.val.left.length+p.val.right.length) ds
  refine ⟨n+1,Nat.succ_pos _,?_⟩
  intro budget
  obtain ⟨b,r⟩ := ceiling (fun pq : Form × Form =>
    Burst.overhead pq.1.val pq.2.val Fixed.P (n+1)) (pairs ds ds)
  refine ⟨budget+b,?_⟩
  intro p l q e k bound hit
  have c := r (p,q) (pairs.mem.mpr ⟨l,e⟩)
  have t := Burst.delay p.val q.val Fixed.P (n+1) (budget+b) k p.property
    (Nat.le_trans (by decide) Burst.lower) (Nat.lt_succ_of_lt (h p l)) hit
  dsimp only at c
  omega

/-- No constant high-pop allowance, including cuts inside sweeps. -/
theorem noPops (M : Milestones) (cost : Nat) : ¬Advances M cost Pops := by
  intro step
  have follows := run (move:=Pops) (fun s => Shift.refl s.ones)
    (fun _ _ _ _ _ a b => Shift.trans a b) step
  obtain ⟨n,_,hard⟩ := slow M.formats
  obtain ⟨m,bad⟩ := hard (cost*(8*n))
  obtain ⟨t,reach⟩ := Burst.reached Fixed.P (Burst.probe n m)
  obtain ⟨s,a⟩ := M.init (Burst.insert (Burst.probe n m))
  obtain ⟨u,_,_,_,b⟩ := follows t _ _ a
  change M.rel (iterateSource CTS.next (CTS.initial (Shape.table Fixed.P) _) _) u at b
  rw [reach] at b
  obtain ⟨v,k,l,g,c⟩ := follows (8*n) (Burst.start Fixed.P n m) u b
  change M.rel (iterateSource CTS.next (Burst.start Fixed.P n m) (8*n)) v at c
  rw [Burst.actual Fixed.P n m] at c
  obtain ⟨p,d,e⟩ := M.format _ _ b
  obtain ⟨q,r,f⟩ := M.format _ _ c
  apply bad p d q r k l
  rw [e,f] at g
  exact g

/-- Even permitting a different raw history at each transition,
provided it starts with the same ordered high residues, cannot help. -/
theorem noCommands (M : Milestones) (cost : Nat) :
    ¬Advances M cost (fun s t k => ∃w : Word,∃i,
      (read w i).ones=s.ones ∧ (read w (i+k)).ones=t.ones) := by
  intro a
  apply noPops M cost
  intro x s h live
  obtain ⟨t,m,b,⟨w,i,f,g⟩,e⟩ := a x s h live
  obtain ⟨k,r,j⟩ := commands w i m
  rw [f,g] at j
  exact ⟨t,k,Nat.le_trans r b,j,e⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Block
