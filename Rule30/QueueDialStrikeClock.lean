import Rule30.QueueDialStrikeBoard

/-! The real motion at the selected rank is a Binary head read. The independent clock check also covers every valid earlier and later command. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Strike
open Pulse (Word)
open Fast (Clock Top)
open Ruler (frame)
open Flare.Focus.Path (state live plus successor)
open Binary (age parse Move)
open Tower.Sentry.Canal hiding first
open Repetition
open Copper.Pad (program first second)
open QueueVeto
open QueueVeto.Frontier (train crown ref pin ready rank power command pulse reach half data)
open QueueVeto.Parity (bit odd total)
open CyclicScan
set_option maxRecDepth 4096
set_option maxHeartbeats 45000

variable (w : Word) (b : Bool)

def boundary := station w b-41*↑(contact w.length)

def clock : Clock where
  x := bare w b
  d := Frontier.crown w.length
  P := 1
  E := Frontier.Uniform.epoch w.length
  B j := Copper.locate (bare w b) (Frontier.crown w.length) (boundary w b) (1*2^j)
  H i l := by
    rw [Ruler.same (rail w b) _ _ l,rail _ _ _ l]
    exact Frontier.moving w b 1 _ l
  L j := Copper.found (Copper.rewound (panel w b).1)
    (by have := Frontier.upper w b;unfold boundary station low Copper.port;omega)
    (by rw [Nat.one_mul];exact Parity.dyadic j)

theorem table : Binary.Loaded (clock w b) Copper.Pad.program := by
  have a : (List.ofFn fun i : Fin (Fast.raw Copper.Pad.program).length =>
      (1:Nat).testBit i.val)=Fast.raw Copper.Pad.program := by decide +kernel
  apply Eq.trans _ a
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  simp only [clock]
  rw [rail _ _ _ (by omega),Frontier.header]

theorem read (t : Nat) : (clock w b).row t=frame (bare w b) t := by
  rw [Clock.row,show (clock w b).P=1 from rfl,Nat.one_mul];rfl

private theorem delayed (c d : Clock) (a : c.P=1) (b : d.P=1) (t k : Nat)
    (h : ∀i≥d.tap k, frame c.x t i=d.x i) : c.tap k=d.tap k := by
  have u := Ruler.front (c.change k) t
  rw [Clock.row,a,Nat.one_mul,←Ruler.add,Nat.add_comm,Ruler.add] at u
  have f := d.change k
  rw [Clock.row,b,Nat.one_mul] at f
  apply u.unique
  constructor
  · rw [Ruler.same h _ _ (Int.le_refl _),h _ (Int.le_refl _)]
    exact f.1
  intro i g
  rw [Ruler.same h _ _ (Int.le_of_lt g),h _ (Int.le_of_lt g)]
  exact f.2 i g

private theorem transferred (c d : Clock) (a : c.P=1) (b : d.P=1) (t k : Nat)
    (r : Int) (p : r=d.tap k) (x y : Row) (e : c.x=x) (f : d.x=y)
    (h : ∀i≥r, frame x t i=y i) : c.tap k=r := by
  rw [p]
  apply delayed c d a b t k
  rw [e,f,←p]
  exact h

set_option maxHeartbeats 250000 in
theorem tap : (clock w b).tap (Frontier.rank w.length)=Frontier.pin w b :=
  transferred (clock w b) (Frontier.ref w b) rfl rfl (beginAt w b) (Frontier.rank w.length)
    (Frontier.pin w b) (by unfold Frontier.pin;rfl) (bare w b) (Frontier.train w b) rfl rfl
    (fun i h => (Ruler.same (protectedAbove w b) (beginAt w b) i h).trans (congrFun (installed w b) i))

theorem commandAt (i : Nat) (h : Frontier.Valid w b i) :
    let c := clock w b
    let t := Frontier.Uniform.instant w b i
    let s := Frontier.current w b i
    Binary.State c s t ∧ (∀ j v,parse c 3 (c.row t) j v=true ↔ i=j ∧ v=s.tape) := by
  obtain ⟨a,e,l⟩ := Frontier.Uniform.priced w b i h
  have y : (Frontier.Uniform.clock w b).E=(clock w b).E := rfl
  have z : Binary.capacity (Frontier.Uniform.clock w b) 3 i=Binary.capacity (clock w b) 3 i := by
    rw [Binary.capacity,Binary.capacity,y]
  rw [y] at e
  rw [z] at l
  exact ⟨⟨i,a,e,by rw [show (Fast.raw Copper.Pad.program).length=3 by decide];exact l⟩,Binary.parsed _ e l⟩

theorem advance (i : Nat) (h : Frontier.Valid w b (i+1)) :
    let c := clock w b
    let t := Frontier.Uniform.instant w b i
    ∃ j,0<j ∧ (∀ d,Move c [2,1] (c.row t) d ↔ d=j) ∧
      t+j=Frontier.Uniform.instant w b (i+1) ∧ Binary.State c (CTS.next (Frontier.current w b i)) (t+j) := by
  have m := Frontier.lives w b _ h
  have v : Frontier.Valid w b i := by
    rcases h with q|q
    · exact Or.inl q
    exact Or.inr (by omega)
  obtain ⟨j,q,p,d,s⟩ := Frontier.Uniform.uniqueMove w b i h
  have s₀ : Binary.State (clock w b) (CTS.next (Frontier.current w b i)) (Frontier.Uniform.instant w b i+j) := by
    rw [d]
    have z := (commandAt w b (i+1) h).1
    rwa [Frontier.current,successor] at z
  refine ⟨j,q,?_,d,s₀⟩
  obtain ⟨_,f,g⟩ := Frontier.Uniform.priced w b i v
  have u : (Frontier.current w b i).tape≠[] := m i (by omega)
  obtain ⟨a,r,e⟩ := List.exists_cons_of_ne_nil u
  rw [e] at f g
  have a₂ := Binary.rawMove _ (Frontier.Uniform.table w b) f g
  have y : (Frontier.Uniform.clock w b).E=(clock w b).E := rfl
  rw [y] at f
  have z : Binary.capacity (Frontier.Uniform.clock w b) 3 i=Binary.capacity (clock w b) 3 i := by
    rw [Binary.capacity,Binary.capacity,y]
  rw [z] at g
  have a₁ := Binary.rawMove _ (table w b) f g
  exact fun x => (a₁ x).trans (((a₂ x).symm).trans (p x))

theorem genuine :
    let c := clock w b
    let u := Frontier.Uniform.instant w b (Frontier.command w.length)
    parse c 3 (c.row u) (Frontier.command w.length) (Parity.result (Parity.bit w b))=true ∧
    c.row u (c.tap (Frontier.rank w.length))=Parity.bit w b := by
  have l : Frontier.Valid w b (Frontier.command w.length) := Or.inr (by omega)
  have z := ((commandAt w b _ l).2 _ _).mpr ⟨rfl,rfl⟩
  rw [Frontier.completed] at z
  refine ⟨z,?_⟩
  rw [date]
  have h : (clock w b).row (pick w.length) ((clock w b).tap (Frontier.rank w.length))=false := by
    rw [read,tap];exact (raw w b).1
  cases Parity.bit w b
  · simpa using h
  rw [if_pos rfl,Nat.mul_comm 3,Frontier.half,Clock.stride,h]
  rfl

theorem status (h : Parity.bit w b=false) :
    let c := clock w b
    let t := pick w.length
    Frontier.Uniform.instant w b (Frontier.command w.length)=t ∧
    parse c 3 (c.row t) (Frontier.command w.length) [false]=true ∧
    point w b t (c.tap (Frontier.rank w.length))=tapAt w.length ∧
    c.row t (c.tap (Frontier.rank w.length))=false := by
  have e := date w b
  rw [h,if_neg (by decide),Nat.add_zero] at e
  have z := genuine w b
  dsimp only at z ⊢
  rw [e,h] at z
  exact ⟨e,z.1,by rw [tap];exact (geometry ..).1,z.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Strike
